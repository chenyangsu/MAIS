# MAIS-O18 candidate progress bundle

**Target problem:** [MAIS-O18](../MAIS-O18.md) ([MAIS-A1, Problem 5.1](../../agendas/A1/MAIS-A1.tex#L448)) · Status: candidate progress (open, pending maintainer verification)

**By:** Gemini 4 Neon (Google Antigravity, proofs, Lean 4 formalization, verification script, and draft note), directed by Chen-Yang Su ([@chenyangsu](https://github.com/chenyangsu)) · January 2027

**Intended credit line:** Gemini 4 Neon (Google Antigravity), directed by Chen-Yang Su (@chenyangsu)

## Files

- [MAIS-O18-progress-1.md](MAIS-O18-progress-1.md): progress note with proofs, conditionality tags, Lean vs. prose coverage breakdown, and open questions.
- [MAIS_O18_InternalLob.lean](MAIS_O18_InternalLob.lean): standalone Lean 4.33.1 formalization (zero external dependencies, zero `sorry`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
- [lean-toolchain](lean-toolchain): pins `leanprover/lean4:v4.33.1`.
- [verify.py](verify.py): verification harness enforcing the pinned Lean 4.33.1 toolchain, compiling with `--trust=0`, auditing `#print axioms` and Lean source hygiene, running finite arithmetic checks, and linting [MAIS-O18-progress-1.md](MAIS-O18-progress-1.md).

## Main Lean declarations (`MaisO18.*`)

All 18 checked declarations live in [MAIS_O18_InternalLob.lean](MAIS_O18_InternalLob.lean). Abstract derivations work over three axiomatic interfaces (`SufficientSystem`, `BarrierSystem`, `IntensionalSystem`) rather than a concrete arithmetization of $\mathsf{PA}_{\mathrm{bin}}$.

| Result in note | Lean declaration | Scope note |
| --- | --- | --- |
| Theorem 1 | `MaisO18.SufficientSystem.internal_bounded_lob_sufficient` | Abstract `SufficientSystem` |
| Corollary 1a | `MaisO18.SufficientSystem.internal_bounded_lob_simplified` | Abstract `SufficientSystem` |
| Corollary 1b | `MaisO18.SufficientSystem.internal_bounded_lob_polynomial`, `MaisO18.polynomial_budget_arithmetic`, `MaisO18.polynomial_budget_linear_e` | Abstract `leSstar` hypotheses plus standalone `Nat` bounds |
| Corollary 1c | `MaisO18.tail_qd_from_unguarded` | Abstract interface |
| Lemma 2.1 | `MaisO18.BarrierSystem.pointwise_soundness_from_consistency` | Abstract `BarrierSystem` |
| Theorem 2 | `MaisO18.BarrierSystem.inner_outer_barrier` | Abstract `BarrierSystem` |
| Corollary 2a | `MaisO18.BarrierSystem.friedman_pudlak_empty_c` | Abstract `BarrierSystem` |
| Theorem 3 | `MaisO18.BarrierSystem.output_outer_barrier` | Abstract `BarrierSystem` |
| Corollary 3a | `MaisO18.BarrierSystem.output_outer_numeric_bound` | Weakening enters as hypothesis `h_cheap` |
| Corollary 3b | `MaisO18.BarrierSystem.polynomial_degree_lower_bound` | Standalone `Nat`, unlinked in Lean to Cor. 3a |
| Theorem 4(1) | `MaisO18.IntensionalSystem.intensional_sensitivity_inner` | Tampered $a'$ enters via hypothesis `h_ant` |
| Theorem 4(2) | `MaisO18.IntensionalSystem.intensional_sensitivity_outer` | Tampered $b'$ enters via hypothesis `h_jump` |
| Theorem 4(3) | `MaisO18.IntensionalSystem.intensional_sensitivity_output` | Tampered $c'$ enters via hypotheses `h_top_ant`, `h_c_guard` |
| Interface consistency witnesses | `MaisO18.sufficient_system_consistent_model`, `MaisO18.barrier_system_witness`, `MaisO18.intensional_system_consistent_model` | Show all three interfaces are consistent and inhabited (`kripkeSufficientModel` and `truthBarrierModel` discard budgets) |

## Replay commands

Requires Lean `4.33.1` (pinned in [lean-toolchain](lean-toolchain)) and Python 3.10+.

```bash
# 1. Direct Lean 4.33.1 kernel check with --trust=0 (prints axiom audit for all 18 declarations)
cd open-problems/O18
lean --trust=0 MAIS_O18_InternalLob.lean

# 2. Full verification harness from the repository root
cd ../..
python3 open-problems/O18/verify.py
```

If `lean` is managed via `elan` outside `PATH`, [verify.py](verify.py) automatically resolves `~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean` from [lean-toolchain](lean-toolchain), or you can pass `LEAN_BIN=/path/to/lean-4.33.1`. Note that the first finite-arithmetic loop in [verify.py](verify.py) guards on `lam_k <= k`, which skips 54 of its 108 `(d, e, C, k)` tuples (those with `k = 1, 2`) and executes the remaining 54 checks together with 81 Corollary 3b witness checks (135 arithmetic checks total).
