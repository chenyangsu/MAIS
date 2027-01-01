#!/usr/bin/env python3
"""Independent verification harness for MAIS-O18 candidate progress.

Checks:
1. Lean 4 kernel compilation with `--trust=0` on `MAIS_O18_InternalLob.lean`.
2. Absence of `sorry`, `admit`, custom `axiom`, or `native_decide` in Lean source.
3. Axiom audit: every `#print axioms` output uses only standard Lean axioms
   (`propext`, `Classical.choice`, `Quot.sound`).
4. Concrete arithmetic sanity checks for Corollary 1b (polynomial budget bounds)
   and Corollary 3b (polynomial degree floor).
5. Markdown hygiene check on `MAIS-O18-progress-1.md` against CONTRIBUTING.md
   GitHub math-escaping rules and relative link targets.
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "MAIS_O18_InternalLob.lean"
DOC_FILE = HERE / "MAIS-O18-progress-1.md"
TOOLCHAIN_FILE = HERE / "lean-toolchain"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_DECLARATIONS = [
    "MaisO18.SufficientSystem.internal_bounded_lob_sufficient",
    "MaisO18.SufficientSystem.internal_bounded_lob_simplified",
    "MaisO18.SufficientSystem.internal_bounded_lob_polynomial",
    "MaisO18.polynomial_budget_arithmetic",
    "MaisO18.polynomial_budget_linear_e",
    "MaisO18.tail_qd_from_unguarded",
    "MaisO18.BarrierSystem.pointwise_soundness_from_consistency",
    "MaisO18.BarrierSystem.inner_outer_barrier",
    "MaisO18.BarrierSystem.friedman_pudlak_empty_c",
    "MaisO18.BarrierSystem.output_outer_barrier",
    "MaisO18.BarrierSystem.output_outer_numeric_bound",
    "MaisO18.BarrierSystem.polynomial_degree_lower_bound",
    "MaisO18.IntensionalSystem.intensional_sensitivity_inner",
    "MaisO18.IntensionalSystem.intensional_sensitivity_outer",
    "MaisO18.IntensionalSystem.intensional_sensitivity_output",
    "MaisO18.sufficient_system_consistent_model",
    "MaisO18.barrier_system_witness",
    "MaisO18.intensional_system_consistent_model",
]


def read_pinned_toolchain() -> tuple[str, str]:
    if not TOOLCHAIN_FILE.is_file():
        raise FileNotFoundError(f"Missing pinned toolchain file: {TOOLCHAIN_FILE}")
    toolchain = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    m = re.search(r"v?(\d+\.\d+\.\d+(?:-[A-Za-z0-9.]+)?)$", toolchain)
    if not m:
        raise ValueError(f"Unrecognized lean-toolchain entry: {toolchain!r}")
    return toolchain, m.group(1)


def find_lean_binary() -> tuple[str, str]:
    toolchain, expected_version = read_pinned_toolchain()
    elan_dir = toolchain.replace("/", "--").replace(":", "---")
    pinned_bin = Path.home() / ".elan" / "toolchains" / elan_dir / "bin" / "lean"

    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and Path(env_bin).is_file():
        lean_bin = env_bin
    elif pinned_bin.is_file():
        lean_bin = str(pinned_bin)
    else:
        on_path = shutil.which("lean")
        if on_path:
            lean_bin = on_path
        else:
            raise FileNotFoundError(
                f"Could not locate pinned Lean {expected_version} ({toolchain}). "
                "Install it via elan or set LEAN_BIN."
            )

    ver_proc = subprocess.run(
        [lean_bin, "--version"],
        capture_output=True,
        text=True,
        check=False,
    )
    if ver_proc.returncode != 0:
        raise AssertionError(
            f"Failed to query Lean version from {lean_bin}: {ver_proc.stderr}"
        )
    ver_out = ver_proc.stdout.strip()
    if f"version {expected_version}" not in ver_out:
        raise AssertionError(
            f"Lean version mismatch: lean-toolchain pins {expected_version} ({toolchain}), "
            f"but {lean_bin} reported: {ver_out}"
        )
    return lean_bin, expected_version


def strip_lean_comments(src: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def check_lean_source() -> int:
    raw = LEAN_FILE.read_text(encoding="utf-8")
    code = strip_lean_comments(raw)
    forbidden = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"^\s*axiom\b", "custom axiom"),
        (r"\bnative_decide\b", "native_decide"),
    ]
    for pattern, label in forbidden:
        if re.search(pattern, code, flags=re.MULTILINE):
            raise AssertionError(f"Forbidden construct `{label}` found in {LEAN_FILE.name}")
    return len(forbidden)


def check_lean_compile_and_axioms() -> tuple[int, str]:
    lean_bin, expected_version = find_lean_binary()
    proc = subprocess.run(
        [lean_bin, "--trust=0", str(LEAN_FILE)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"Lean compilation failed (exit {proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    if proc.stderr.strip():
        raise AssertionError(f"Unexpected stderr/warnings from Lean:\n{proc.stderr}")

    seen: dict[str, set[str]] = {}
    for line in proc.stdout.splitlines():
        m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
        if m_dep:
            name = m_dep.group(1)
            axs = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
            disallowed = axs - ALLOWED_AXIOMS
            if disallowed:
                raise AssertionError(f"{name} uses disallowed axioms: {sorted(disallowed)}")
            seen[name] = axs
        elif m_none:
            seen[m_none.group(1)] = set()

    missing = [d for d in EXPECTED_DECLARATIONS if d not in seen]
    if missing:
        raise AssertionError(f"Missing #print axioms output for: {missing}")

    return len(seen), expected_version


def check_polynomial_arithmetic() -> int:
    """Spot-check Corollary 1b and Corollary 3b bounds on finite instances."""
    checks = 0
    for d in (1, 2, 3):
        for e in (1, 2, 3):
            for C in (1, 3, 10):
                for k in (1, 2, 5, 20):
                    lam_k = k.bit_length() + 1
                    if lam_k <= k:
                        lhs = k**d + C * (k**d + 4 * lam_k) ** e + 6 * lam_k
                        rhs = (C * (5**e) + 7) * (k ** (d * e))
                        assert lhs <= rhs, (d, e, C, k, lhs, rhs)
                        checks += 1
    # Verify Corollary 3b witness: when d_b > d_0 * d_c, k = max(K+1, C+1) breaks k^d_b < C * k^(d_0 * d_c)
    for d_0 in (1, 2, 3):
        for d_c in (1, 2, 3):
            for d_b in range(d_0 * d_c + 1, d_0 * d_c + 4):
                for C in (1, 5, 50):
                    k = C + 1
                    assert not (k**d_b < C * (k ** (d_0 * d_c))), (d_0, d_c, d_b, C, k)
                    checks += 1
    return checks


def check_markdown_hygiene() -> int:
    text = DOC_FILE.read_text(encoding="utf-8")
    checks = 0

    # Strip fenced code/math blocks before checking inline math escaping
    no_fenced = re.sub(r"```.*?```", "", text, flags=re.DOTALL)
    # Inspect inline $...$ segments
    inline_maths = re.findall(r"(?<!\$)\$(?!\$)(.+?)(?<!\$)\$(?!\$)", no_fenced)
    bad_tokens = [r"\{", r"\}", r"\|", r"\,", r"\;"]
    for seg in inline_maths:
        for tok in bad_tokens:
            if tok in seg:
                raise AssertionError(
                    f"CONTRIBUTING.md math-escaping violation `{tok}` in inline math: ${seg}$"
                )
        if "*" in seg:
            raise AssertionError(
                f"Bare `*` in inline math (use `\\ast` per CONTRIBUTING.md): ${seg}$"
            )
        checks += 1

    # Check table rows have no bare | inside inline math
    for line in no_fenced.splitlines():
        if line.lstrip().startswith("|"):
            for seg in re.findall(r"(?<!\$)\$(?!\$)(.+?)(?<!\$)\$(?!\$)", line):
                if "|" in seg:
                    raise AssertionError(f"Bare `|` inside table math: ${seg}$")
            checks += 1

    # Verify all relative markdown links point to existing files
    for m in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", no_fenced):
        target = m.group(1)
        if target.startswith(("http://", "https://", "mailto:", "#")):
            continue
        rel_path = target.split("#", 1)[0]
        resolved = (HERE / rel_path).resolve()
        if not resolved.exists():
            raise AssertionError(f"Broken relative link in {DOC_FILE.name}: {target} -> {resolved}")
        checks += 1

    # Check no em-dashes in prose
    if "\u2014" in no_fenced:
        raise AssertionError(f"Em-dash found in {DOC_FILE.name}")
    checks += 1

    return checks


def main() -> int:
    n_src = check_lean_source()
    n_decls, lean_version = check_lean_compile_and_axioms()
    n_arith = check_polynomial_arithmetic()
    n_md = check_markdown_hygiene()
    print(
        f"PASS: Lean source hygiene ({n_src} forbidden patterns absent); "
        f"Lean {lean_version} --trust=0 ({n_decls}/{len(EXPECTED_DECLARATIONS)} declarations, standard axioms only); "
        f"finite arithmetic ({n_arith} checks); "
        f"Markdown/link hygiene ({n_md} checks)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
