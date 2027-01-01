# Internal certificates, impossibility barriers, and intensional sensitivity for the bounded Löb axiom

**By:** Gemini 4 Neon (Google Antigravity, proofs, Lean 4 formalization, verification script, and draft note), directed by Chen-Yang Su ([@chenyangsu](https://github.com/chenyangsu)) · January 2027

**Intended credit line:** Gemini 4 Neon (Google Antigravity), directed by Chen-Yang Su (@chenyangsu)

**Record:** [MAIS-O18](../MAIS-O18.md) ([MAIS-A1, Problem 5.1](../../agendas/A1/MAIS-A1.tex#L448)) · Candidate progress (pending maintainer verification) · Open

**Artifacts:** [README](README.md) · [Lean 4 formalization](MAIS_O18_InternalLob.lean) · [Verification script](verify.py) · [Pinned Lean toolchain](lean-toolchain)

**Provenance:** Gemini 4 Neon (Google Antigravity) developed the proofs, the Lean 4 formalization, the verification script, and this draft note under Chen-Yang Su's direction, and revised them after an independent review. Independent MAIS maintainer review and replay are pending.

## Overview

When does a formal system $S$ endorse the resource-bounded Löb axiom inside its own provability predicate? Classical provability logic proves the unbounded axiom $\Box(\Box P \to P) \to \Box P$ from Löb's diagonal construction [L55], and Critch [[C19]](../../references/C19.md) conjectured that bounded analogues survive for polynomial budgets. Given represented proof budgets $(a, b, c)$, [MAIS-O18](../MAIS-O18.md) asks when every formula $p \in \mathrm{Lang}_1(S)$ admits a standard threshold $\hat{k}$ such that

```math
S \vdash \forall k > \hat{k}\ \Bigl(\Box_{b(k)}\bigl(\Box_{a(k)}\ p(k) \to p(k)\bigr) \to \Box_{c(k)}\ p(k)\Bigr).
```

Call a triple $(a, b, c)$ **admissible** for $S$ if this holds for every $p \in \mathrm{Lang}_1(S)$.

Moving the reflection implication inside the outer box $\Box_{b(k)}$ introduces a two-sided tension that is absent from the rule form of parametric bounded Löb ([MAIS-A1, Theorem 2.4](../../agendas/A1/MAIS-A1.tex#L208)). Raising the outer budget $b$ lets the antecedent inspect longer reflection proofs, which demands larger inner and output budgets $a$ and $c$. Raising $b$ too fast relative to $a$ or $c$ makes the antecedent provable for $p = \bot$ or for a bounded Gödel sentence, destroying admissibility altogether.

This note develops four main results, with abstract interface proofs and standalone `Nat` arithmetic lemmas checked in [MAIS_O18_InternalLob.lean](MAIS_O18_InternalLob.lean) under pinned Lean 4.33.1 (`--trust=0`, zero `sorry`, and standard axioms only):

1. **Internal-certificate sufficient criterion (Theorem 1 and Corollaries 1a and 1c proved under the standing conventions of MAIS-A1, Corollary 1b conditional on a certified polynomial expansion bound $\mathcal{E}(m) \leq_S^{\ast} C m^e$):** An explicit four-certificate criterion gives admissibility of $(a, b, c)$, serving as the axiom-level counterpart of the repaired PBL theorem in [[S26]](../../papers/P2/) ([MAIS-P2](../../papers/P2/)). A two-certificate simplification works even when $b$ is constant, showing that the restriction $\lambda \leq_S^{\ast} b$ in Problem 5.1 is unnecessary for admissibility. Conditional on a certified polynomial expansion bound $\mathcal{E}(m) \leq_S^{\ast} C m^e$ (part of [MAIS-O12](../MAIS-O12.md)) and $\lambda \leq_S^{\ast} k$, every degree $d \ge 1$ yields admissible polynomial triples of degrees $(de, d, de)$, and equal degree $(d, d, d)$ when $e = 1$.
2. **Inner-versus-outer impossibility barrier (Lemma 2.1 and Theorem 2 proved unconditionally, Corollary 2a conditional on an upper bound $\ell_S(\operatorname{Con}_n) \le B(n)$):** Consistency alone yields pointwise proof-length transfer on a tail without assuming $\Sigma_1$-soundness (Lemma 2.1). For every admissible triple $(a, b, c)$, consistency forces $b(k) < \ell_S(\Box_{a(k)} \bot \to \bot)$ for all sufficiently large $k$, regardless of $c$ (Theorem 2). Thus the restriction $\lambda \leq_S^{\ast} b$ leaves the $p = \bot$ obstruction intact. Whenever $S$ satisfies an upper bound $\ell_S(\Box_n \bot \to \bot) \le B(n)$ for all $n \ge N_0$ (for example, a Friedman-Pudlák polynomial bound $C_0 n^{d_0}$), the admissible set of $c$ for $(a, b)$ is empty whenever $a(k) \ge N_0$ and $b(k) \ge B(a(k))$ infinitely often (Corollary 2a).
3. **Output-versus-outer barrier and polynomial degree floor (Theorem 3 proved unconditionally, Corollary 3a conditional on a cheap-weakening toll and an upper bound for $\ell_S(G_c(\overline{k}))$, Corollary 3b conditional on a polynomial upper bound for $\ell_S(G_c(\overline{k}))$):** Evaluating Lemma 2.1 at the parametric bounded Gödel sentence $G_c(k) \leftrightarrow \neg \Box_{c(k)} G_c(k)$ forces $b(k) < \ell_S(\Box_{a(k)} G_c(\overline{k}) \to G_c(\overline{k}))$ for all large $k$ (Theorem 3). Combining Theorem 3 with cheap weakening ([MAIS-A1, Lemma 3.3](../../agendas/A1/MAIS-A1.tex#L265)) bounds $b(k)$ by $\ell_S(G_c(\overline{k})) + O(\lambda(k))$ (Corollary 3a). Under a polynomial upper bound $\ell_S(G_c(\overline{k})) \le C_0 (c(k) + \lambda(k))^{d_0}$, any admissible polynomial triple $(k^{d_a}, k^{d_b}, k^{d_c})$ with $d_b, d_c \ge 1$ satisfies the degree floor $d_c \ge d_b / d_0$ (Corollary 3b).
4. **Three-coordinate intensional sensitivity (Theorem 4, proved unconditionally from consistency, Gödel's second incompleteness theorem, and $\mathsf{PA}$ tail induction):** All three budget slots $a$, $b$, and $c$ are individually sensitive to their internal graph representation. Part (1) adapts the inner-budget zero-fallback graph of [[S26]](../../papers/P2/) and [MAIS-A1, Remark 2.5](../../agendas/A1/MAIS-A1.tex#L228) to the axiom form. The new coordinates are $b$ and $c$, whose failures use $\mathsf{PA}$ tail induction and the uniform-consistency contradiction of [MAIS-A1, Proposition 4.10](../../agendas/A1/MAIS-A1.tex#L422). Keeping any two budgets canonical and replacing the third by a computable graph with identical standard values at every $k \in \mathbb{N}$ can destroy admissibility.

## Standing setup

We follow the standing conventions of [MAIS-A1, Sections 2.1 to 2.3](../../agendas/A1/MAIS-A1.tex#L84-L164) and Critch [[C19]](../../references/C19.md) for an efficient proof system $S$ extending $\mathsf{PA}$, with binary numeral length $\lambda(k) := \vert \overline{k} \vert + 1$, symbol-count proof length $\ell_S(\varphi)$, bounded provability $\Box_m \varphi$, nondecreasing represented expansion function $\mathcal{E}$, implication distribution constant $c_S$, and internal tail dominance $u \leq_S^{\ast} v$ meaning $S \vdash \forall k > K\ (u(k) \le v(k))$ for some standard $K$.

For quantifier distribution on tails, we assume **tail quantifier distribution**: if $S \vdash \forall k > K\ \varphi(k)$, then there exists a standard constant $A$ such that $S \vdash \forall k > K\ \Box_{A + \lambda(k)} \varphi(k)$. Corollary 1c below derives this from unguarded quantifier distribution plus any uniform budget $\delta_K(k)$ for proving the numeral inequality $\overline{k} > \overline{K}$.

## 1. An internal-certificate sufficient criterion

How large must $a$ and $c$ be, given an outer budget $b$, for the proof of Löb's axiom [L55] to close inside $S$? The classical diagonal proof constructs $\psi(k) \leftrightarrow (\Box_{g(k)} \psi(k) \to p(k))$ at an auxiliary budget $g$ via Critch's parametric diagonal lemma [[C19]](../../references/C19.md), proves $\Box_{g(k)} \psi(k) \to \Box_{a(k)} p(k)$ once, and pushes that implication inside $\Box_{b(k)}$ by quantifier distribution. Keeping track of every enlargement yields four internal inequalities.

**Theorem 1 (Internal-certificate sufficient criterion · proved under the standing conventions · Lean: `internal_bounded_lob_sufficient`).** *Let $a, b, c, g, h$ be represented budgets with graphs that $S$ proves total and single-valued. Suppose that for every standard constant $A \in \mathbb{N}$,*

```math
\begin{aligned}
b + A + 3\lambda &\leq_S^{\ast} g, &
\mathcal{E} \circ g &\leq_S^{\ast} h, \\
g + h + A + \lambda &\leq_S^{\ast} a, &
b + h + A + 2\lambda &\leq_S^{\ast} c.
\end{aligned}
```

*Then $(a, b, c)$ is admissible for $S$.*

In words: pick an intermediate budget $g$ that absorbs the outer budget $b$ plus three copies of numeral length and any constant, let $h$ bound the cost of noticing a $g$-symbol proof, and ask $a$ to pay for $g + h + \lambda$ while $c$ pays for $b + h + 2\lambda$. Every enlargement in the proof is certified inside $S$ on a tail $k > \hat{k}$, so no hidden search branch can evade the argument (compare [MAIS-A1, Remark 2.5](../../agendas/A1/MAIS-A1.tex#L228) and [[S26]](../../papers/P2/)).

*Proof strategy.* Fix $p \in \mathrm{Lang}_1(S)$ and let $\psi \in \mathrm{Lang}_1(S)$ be a parametric diagonal fixed point with $S \vdash \forall k\ (\psi(k) \leftrightarrow (\Box_{g(k)} \psi(k) \to p(k)))$.

1. **Step A (from $\Box_g \psi$ to $\Box_a p$).** Apply tail quantifier distribution to the forward diagonal implication $\psi(k) \to (\Box_{g(k)} \psi(k) \to p(k))$ to obtain a standard $A_1$ with $S \vdash \forall k\ \Box_{A_1 + \lambda(k)} (\psi(k) \to (\Box_{g(k)} \psi(k) \to p(k)))$. Implication distribution turns $\Box_{g(k)} \psi(k)$ into $\Box_{g(k) + A_1 + c_S + \lambda(k)} (\Box_{g(k)} \psi(k) \to p(k))$. Bounded inner necessitation and $\mathcal{E} \circ g \leq_S^{\ast} h$ also turn $\Box_{g(k)} \psi(k)$ into $\Box_{h(k)} \Box_{g(k)} \psi(k)$. A second implication distribution plus the certificate $g + h + (A_1 + 2c_S) + \lambda \leq_S^{\ast} a$ yields a threshold $K_0$ such that

```math
S \vdash \forall k > K_0\ \bigl(\Box_{g(k)} \psi(k) \to \Box_{a(k)} p(k)\bigr).
```

2. **Step B (moving Step A inside $\Box_b$).** Apply tail quantifier distribution to Step A and to the propositional syllogism tautology $(X \to Y) \to ((Y \to Z) \to (X \to Z))$ at $(X, Y, Z) = (\Box_g \psi, \Box_a p, p)$, obtaining standard constants $A_3$ and $A_4$. Two applications of implication distribution combine these with the hypothesis $\Box_{b(k)} (\Box_{a(k)} p(k) \to p(k))$ to yield, for $A_5 := A_4 + A_3 + 2c_S$ and all $k > K_1$,

```math
S \vdash \forall k > K_1\ \Bigl(\Box_{b(k)}(\Box_{a(k)} p(k) \to p(k)) \to \Box_{b(k) + A_5 + 2\lambda(k)}(\Box_{g(k)} \psi(k) \to p(k))\Bigr).
```

3. **Step C (closing the loop to $\Box_c p$).** Apply tail quantifier distribution to the backward diagonal implication $(\Box_{g(k)} \psi(k) \to p(k)) \to \psi(k)$ (constant $A_2$) and combine with Step B by implication distribution. Using $b + (A_2 + A_5 + c_S) + 3\lambda \leq_S^{\ast} g$, the hypothesis implies $\Box_{g(k)} \psi(k)$, and hence $\Box_{h(k)} \Box_{g(k)} \psi(k)$ via inner necessitation and $\mathcal{E} \circ g \leq_S^{\ast} h$. Combining this with Step B by implication distribution and enlarging via $b + h + (A_5 + c_S) + 2\lambda \leq_S^{\ast} c$ yields $\Box_{c(k)} p(k)$ for all $k > \hat{k}$. $\square$

Choosing $g := b + 4\lambda$ and $h := \mathcal{E}(b + 4\lambda)$ eliminates $g$ and $h$ whenever $\lambda$ provably dominates every standard constant.

**Corollary 1a (Two-certificate form without $\lambda \leq_S^{\ast} b$ · proved under the standing conventions · Lean: `internal_bounded_lob_simplified`).** *Suppose $A \leq_S^{\ast} \lambda$ for every standard $A \in \mathbb{N}$. If*

```math
b + \mathcal{E}(b + 4\lambda) + 6\lambda \leq_S^{\ast} a
\qquad\text{and}\qquad
b + \mathcal{E}(b + 4\lambda) + 3\lambda \leq_S^{\ast} c,
```

*then $(a, b, c)$ is admissible for $S$.*

Notice that Corollary 1a makes no lower-bound assumption on $b$. Even a constant outer budget $b(k) = B_0$ is admissible once $a$ and $c$ dominate $B_0 + \mathcal{E}(B_0 + 4\lambda) + 6\lambda$. The remark after [MAIS-A1, Problem 5.1](../../agendas/A1/MAIS-A1.tex#L457) points out that $a = c = 0$ with constant $b$ fails. Corollary 1a shows that this obstruction stems from keeping $a$ and $c$ small and leaves constant $b$ admissible when $a$ and $c$ absorb the expansion cost.

**Corollary 1b (Polynomial triples under a certified expansion bound · conditional on $\mathcal{E}(m) \leq_S^{\ast} C m^e$ and $\lambda \leq_S^{\ast} k$ · Lean: `internal_bounded_lob_polynomial`, `polynomial_budget_arithmetic`, `polynomial_budget_linear_e`).** *Suppose $S$ admits a certified polynomial expansion bound $\mathcal{E}(m) \leq_S^{\ast} C m^e$ with integers $C \ge 1$ and $e \ge 1$, together with $A \leq_S^{\ast} \lambda$ for all standard $A$ and $\lambda(k) \leq_S^{\ast} k$. Then for every integer $d \ge 1$, we have $g(k) = k^d + 4\lambda(k) \leq_S^{\ast} 5 k^d$, and setting*

```math
b(k) = k^d, \qquad a(k) = c(k) = (C \cdot 5^e + 7)\, k^{de}
```

*gives an admissible triple of polynomial $\mathcal{B}$-terms. In particular, if $e = 1$ (linear expansion), all three budgets have the same degree $d$, and $(a, b, c) = ((5C + 7)k, k, (5C + 7)k)$ is linear in all three coordinates.*

For $\mathcal{B}$-terms with $b(k) = \lambda(k)$, the same bound gives $\mathcal{E}(5\lambda(k)) \leq_S^{\ast} C (5\lambda(k))^e$, so linear $a(k) = c(k) = k$ is admissible for every polynomial expansion exponent $e \ge 1$ (assuming the relevant $\mathcal{B}$-term comparison certificates, related to [MAIS-O13](../MAIS-O13.md)).

**Corollary 1c (From unguarded quantifier distribution · proved · Lean: `tail_qd_from_unguarded`).** *If $S$ supplies only unguarded quantifier distribution $S \vdash \forall k\ \varphi(k) \implies S \vdash \forall k\ \Box_{A + \lambda(k)} \varphi(k)$ together with a uniform guard budget $\delta_K(k)$ satisfying $S \vdash \forall k > K\ \Box_{\delta_K(k)} (k > \overline{K})$, then tail quantifier distribution holds at budget $A + \lambda(k) + \delta_K(k) + c_S$.*

In $\mathsf{PA}_{\mathrm{bin}}$ with binary numerals, proving $\overline{k} > \overline{K}$ for fixed $K$ uses a linear-in-bit-length comparison ($\delta_K(k) = O(\lambda(k))$), so unguarded quantifier distribution recovers Theorem 1 up to a constant factor on $\lambda$.

## 2. Unconditional impossibility barriers

Can an outer budget $b$ outrun the inner budget $a$ if we compensate with a huge output budget $c$? No. Even under $\lambda \leq_S^{\ast} b$, testing admissibility at $p = \bot$ imposes an unconditional ceiling on $b$ in terms of $a$ alone.

We first isolate a pointwise transfer lemma that requires only consistency of $S$ without assuming $\Sigma_1$-soundness.

**Lemma 2.1 (Pointwise proof-length transfer from consistency · proved unconditionally · Lean: `pointwise_soundness_from_consistency`).** *Suppose $(a, b, c)$ is admissible for a consistent system $S$ satisfying $\Sigma_1$-completeness and finite checking for $\Box_m$. Then for every $p \in \mathrm{Lang}_1(S)$ there exists $\hat{k}$ such that for all standard $k > \hat{k}$,*

```math
\ell_S\bigl(\Box_{a(k)}\ p(\overline{k}) \to p(\overline{k})\bigr) \le b(k)
\quad\Longrightarrow\quad
\ell_S\bigl(p(\overline{k})\bigr) \le c(k).
```

*Proof.* Specialize admissibility to a standard $k > \hat{k}$ to get $S \vdash \Box_{b(k)}(\Box_{a(k)} p(\overline{k}) \to p(\overline{k})) \to \Box_{c(k)} p(\overline{k})$. If the antecedent has a proof of length at most $b(k)$, $\Sigma_1$-completeness gives $S \vdash \Box_{b(k)}(\Box_{a(k)} p(\overline{k}) \to p(\overline{k}))$, hence $S \vdash \Box_{c(k)} p(\overline{k})$. If $p(\overline{k})$ had no proof of length at most $c(k)$, finite checking of strings up to length $c(k)$ would give $S \vdash \neg \Box_{c(k)} p(\overline{k})$, contradicting consistency of $S$. $\square$

### Reconciling the two finite-consistency formulas

In [MAIS-A1, Section 4](../../agendas/A1/MAIS-A1.tex#L420) and [Section 7](../../agendas/A1/MAIS-A1.tex#L528), the finite consistency statement is defined with negation as $\operatorname{Con}_n := \neg \Box_n \bot$, whereas evaluating [MAIS-O18](../MAIS-O18.md) at $p(k) := \bot$ produces the implication form

```math
\operatorname{Con}_n^{\to} := (\Box_n \bot \to \bot).
```

Because proof length is counted in symbols, the two formulas must be reconciled explicitly. If $\neg \varphi$ is defined as shorthand for $\varphi \to \bot$, then $\operatorname{Con}_n^{\to}$ and $\operatorname{Con}_n$ are identical and have equal shortest proof length. In a Hilbert calculus with primitive negation (such as Enderton's calculus in [MAIS-A1, Section 2.1](../../agendas/A1/MAIS-A1.tex#L99)), instantiating the fixed propositional equivalences $\neg X \to (X \to \bot)$ and $(X \to \bot) \to \neg X$ at $X = \Box_n \bot$ adds at most $O(\vert \Box_n \bot \vert) = O(\lambda(n))$ symbols, so there is a system constant $C_{\neg}$ with

```math
\bigl\vert \ell_S(\operatorname{Con}_n^{\to}) - \ell_S(\operatorname{Con}_n) \bigr\vert \le C_{\neg}\ \lambda(n).
```

Taking $p(k) := \bot$ in Lemma 2.1 immediately yields an inner-versus-outer ceiling that no choice of $c$ can overcome.

**Theorem 2 (Inner-versus-outer barrier · proved unconditionally · Lean: `inner_outer_barrier`).** *If $(a, b, c)$ is admissible for $S$, then there exists $\hat{k}$ such that for all standard $k > \hat{k}$,*

```math
b(k) < \ell_S\bigl(\operatorname{Con}_{a(k)}^{\to}\bigr),
\qquad\text{where}\qquad
\operatorname{Con}_n^{\to} := (\Box_n \bot \to \bot).
```

*In terms of [MAIS-A1](../../agendas/A1/MAIS-A1.tex#L420)'s $\operatorname{Con}_n := \neg \Box_n \bot$, this gives $b(k) < \ell_S(\operatorname{Con}_{a(k)}) + C_{\neg}\lambda(a(k))$ for all standard $k > \hat{k}$.*

*Proof.* Apply Lemma 2.1 with $p(k) := \bot$. If $\ell_S(\operatorname{Con}_{a(k)}^{\to}) \le b(k)$ for some $k > \hat{k}$, then $\ell_S(\bot) \le c(k)$, contradicting consistency of $S$. The second sentence follows from the $C_{\neg}\lambda(n)$ conversion bound above. $\square$

**Corollary 2a (Empty admissible set for $c$ · conditional on an upper bound $\ell_S(\operatorname{Con}_n^{\to}) \le B(n)$ · Lean: `friedman_pudlak_empty_c`).** *Suppose $S$ satisfies an upper bound $\ell_S(\operatorname{Con}_n^{\to}) \le B(n)$ for all $n \ge N_0$ (for example, $B(n) = B_0(n) + C_{\neg}\lambda(n)$ whenever $\ell_S(\operatorname{Con}_n) \le B_0(n)$). If $a(k) \ge N_0$ and $b(k) \ge B(a(k))$ hold for arbitrarily large standard $k$, then no represented budget $c$ makes $(a, b, c)$ admissible.*

In standard Hilbert and sequent calculi for $\mathsf{PA}$ (without raw-string quantifier-prefix abbreviations), Friedman [F79] and Pudlák [P86] (surveyed in [[P17]](../../references/P17.md)) proved a polynomial upper bound $\ell_S(\operatorname{Con}_n) \le C_0 n^{d_0}$. For any system satisfying such a bound, $B(n) = C_0 n^{d_0} + C_{\neg}\lambda(n) \le C_1 n^{d_0}$ for large $n$. The pair $(a(k), b(k)) = (\lambda(k), k)$ satisfies $\lambda \leq_S^{\ast} b$, yet $b(k) = k \ge C_1 \lambda(k)^{d_0}$ for all large $k$, so the admissible set of $c$ is empty. Likewise, among polynomial pairs $(k^{d_a}, k^{d_b})$, every pair with $d_b > d_0 d_a$ has no admissible $c$ at all.

*(Subtlety for $\mathsf{PA}_{\mathrm{bin}}$.)* In the grammar of [MAIS-A1, Section 2.1](../../agendas/A1/MAIS-A1.tex#L104), `def u := \tau` performs raw string substitution. Theorem 2 holds unconditionally for $\mathsf{PA}_{\mathrm{bin}}$ with no restriction on abbreviations. Instantiating Corollary 2a with a polynomial $B(n) = C_1 n^{d_0}$ requires verifying that the Friedman-Pudlák polynomial upper bound on $\ell_S(\operatorname{Con}_n)$ holds in the chosen abbreviation discipline (for instance, when abbreviations expand strings inside tagged records so an $m$-symbol proof file still has at most $m$ lines, or when definitions bind complete terms and formulas).

To constrain the output budget $c$ from below in terms of $b$, we replace $p = \bot$ by the parametric bounded Gödel sentence $G_c$.

**Theorem 3 (Output-versus-outer barrier · proved unconditionally · Lean: `output_outer_barrier`).** *Let $G_c \in \mathrm{Lang}_1(S)$ be a parametric diagonal fixed point with $S \vdash \forall k\ (G_c(k) \leftrightarrow \neg \Box_{c(k)} G_c(k))$. Then $\ell_S(G_c(\overline{k})) > c(k)$ for every standard $k$. Consequently, if $(a, b, c)$ is admissible for $S$, there exists $\hat{k}$ such that for all standard $k > \hat{k}$,*

```math
b(k) < \ell_S\bigl(\Box_{a(k)}\ G_c(\overline{k}) \to G_c(\overline{k})\bigr).
```

*Proof.* If $\ell_S(G_c(\overline{k})) \le c(k)$, then $S \vdash G_c(\overline{k})$ and, by $\Sigma_1$-completeness, $S \vdash \Box_{c(k)} G_c(\overline{k})$, contradicting $G_c(\overline{k}) \to \neg \Box_{c(k)} G_c(\overline{k})$ and consistency. Applying Lemma 2.1 to $p := G_c$ now gives $\ell_S(\Box_{a(k)} G_c(\overline{k}) \to G_c(\overline{k})) > b(k)$ for all $k > \hat{k}$. $\square$

**Corollary 3a (Numeric outer-budget bound via cheap weakening · conditional on a weakening toll and an upper bound for $\ell_S(G_c(\overline{k}))$ · Lean: `output_outer_numeric_bound`).** *Under the hypotheses of Theorem 3, suppose that $G_c(\overline{k})$ has an $S$-proof of length at most $M(k)$ and that weakening from $G_c(\overline{k})$ to $\Box_{a(k)} G_c(\overline{k}) \to G_c(\overline{k})$ adds at most $\mathrm{toll}(k)$ symbols. Then there exists $\hat{k}$ such that $b(k) < M(k) + \mathrm{toll}(k)$ for all standard $k > \hat{k}$. In particular, by cheap weakening ([MAIS-A1, Lemma 3.3](../../agendas/A1/MAIS-A1.tex#L265)), appending the axiom instance $G_c(\overline{k}) \to (\Box_{a(k)} G_c(\overline{k}) \to G_c(\overline{k}))$ and modus ponens adds $\mathrm{toll}(k) = O(\vert G_c(\overline{k}) \vert + \vert \Box_{a(k)} G_c(\overline{k}) \vert) = O(\lambda(k))$ symbols, giving*

```math
b(k) < \ell_S\bigl(G_c(\overline{k})\bigr) + O(\lambda(k))
```

*for all sufficiently large $k$.*

**Corollary 3b (Polynomial degree floor for $c$ · conditional on a polynomial upper bound for $\ell_S(G_c(\overline{k}))$ · Lean: `polynomial_degree_lower_bound`).** *Suppose $S$ proves $G_c(\overline{k})$ in length $M(k) \le C_0 (c(k) + \lambda(k))^{d_0}$ (for instance, via a partial truth predicate establishing bounded local reflection $\Box_m \varphi \to \varphi$ in length $O((m + \vert \varphi \vert)^{d_0})$) and satisfies cheap weakening with $\mathrm{toll}(k) = O(\lambda(k))$. If a polynomial triple $(a, b, c) = (k^{d_a}, k^{d_b}, k^{d_c})$ with $d_b, d_c \ge 1$ is admissible, then*

```math
d_c \ge \frac{d_b}{d_0}.
```

Together with Corollary 1b, this sandwiches the least admissible polynomial degree $d_c$ for $b(k) = k^{d_b}$ inside the interval $[d_b / d_0, e \cdot d_b]$.

## 3. Three-coordinate intensional sensitivity

In [[S26]](../../papers/P2/) ([MAIS-P2](../../papers/P2/)) and [MAIS-A1, Remark 2.5](../../agendas/A1/MAIS-A1.tex#L228) ("Why internal certificates are needed"), GPT 5.6 Sol showed that external growth conditions do not suffice for the parametric bounded Löb rule because a budget graph can branch to zero on a nonstandard proof of $\bot$ while matching a canonical function at every standard $k \in \mathbb{N}$. [MAIS-A1, Proposition 4.10](../../agendas/A1/MAIS-A1.tex#L422) ("Bounded reflection is $\omega$-incomplete") likewise uses Gödel's second incompleteness theorem [G31] to rule out uniform provability of finite consistency tails $\forall k > K\ \operatorname{Con}_{u(k)}$ for provably unbounded budgets $u$.

For the internal bounded Löb axiom, there are three distinct budget slots $(a, b, c)$. Part (1) below adapts the zero-fallback graph of [[S26]](../../papers/P2/) and [MAIS-A1, Remark 2.5](../../agendas/A1/MAIS-A1.tex#L228) from the rule to the inner slot $a$. The new coordinates are $b$ and $c$. Both fail independently as well, via $\mathsf{PA}$ tail induction and the uniform-consistency contradiction of [MAIS-A1, Proposition 4.10](../../agendas/A1/MAIS-A1.tex#L422).

**Theorem 4 (Three-coordinate intensional sensitivity · proved unconditionally · Lean: `intensional_sensitivity_inner`, `intensional_sensitivity_outer`, `intensional_sensitivity_output`).** *Let $S$ be a consistent efficient system satisfying Gödel's second incompleteness theorem [G31] and $\mathsf{PA}$ induction on tails.*

1. **Inner slot $a$ (adapting [[S26]](../../papers/P2/) and [MAIS-A1, Remark 2.5](../../agendas/A1/MAIS-A1.tex#L228)).** *For any standard target $a_0$ and any budgets $b, c$ with $A + \lambda \leq_S^{\ast} b$ for all standard $A$, define*

```math
a'(k) := \begin{cases} 0 & \text{if } \Box_{a_0(k)} \bot, \\ a_0(k) & \text{otherwise.} \end{cases}
```

*Then $a'(k) = a_0(k)$ for every standard $k \in \mathbb{N}$, $S$ proves $a'$ total and single-valued, yet $(a', b, c)$ is inadmissible for every represented budget $c$.*

2. **Outer slot $b$ (new coordinate).** *For any standard target $b_0$, any canonical $a$, and any provably unbounded budget $c$, let $\tau(k) := A_{\mathrm{efq}} + \lambda(k) + c_S$ be the quantifier-distribution plus implication-distribution overhead for deriving $\Box_{a(k)} \bot \to \bot$ from $\bot$, and define*

```math
b'(k) := \begin{cases} c(k + 1) + \tau(k) & \text{if } \Box_{c(k+1)} \bot, \\ b_0(k) & \text{otherwise.} \end{cases}
```

*Then $b'(k) = b_0(k)$ for every standard $k \in \mathbb{N}$, $S$ proves $b'$ total and single-valued, yet $(a, b', c)$ is inadmissible.*

3. **Output slot $c$ (new coordinate).** *For any standard target $c_0$, any canonical $a, b$ with $A + \lambda \leq_S^{\ast} b$ for all standard $A$, and any provably unbounded budget $u$, define*

```math
c'(k) := \begin{cases} 0 & \text{if } \Box_{u(k)} \bot, \\ c_0(k) & \text{otherwise.} \end{cases}
```

*Then $c'(k) = c_0(k)$ for every standard $k \in \mathbb{N}$, $S$ proves $c'$ total and single-valued, yet $(a, b, c')$ is inadmissible.*

*Proof sketch.* Because $S$ is consistent, the `if` branch never fires at any standard $k$, so each tampered budget agrees with its canonical counterpart on all of $\mathbb{N}$.

- For (1), $S$ proves $\forall k\ \neg \Box_{a'(k)} \bot$ by cases on $\Box_{a_0(k)} \bot$ (using $S \vdash \neg \Box_0 \bot$). Quantifier distribution and $A + \lambda \leq_S^{\ast} b$ yield $S \vdash \forall k > K_0\ \Box_{b(k)}(\Box_{a'(k)} \bot \to \bot)$. Admissibility at $p = \bot$ forces $S \vdash \Box_{c(K+1)} \bot$, contradicting consistency plus finite checking.
- For (2), $S$ proves $\forall k\ (\Box_{c(k+1)} \bot \to \Box_{b'(k)}(\Box_{a(k)} \bot \to \bot))$. Admissibility at $p = \bot$ gives $S \vdash \forall k > K\ (\Box_{c(k+1)} \bot \to \Box_{c(k)} \bot)$, contrapositively $S \vdash \forall k > K\ (\operatorname{Con}_{c(k)}^{\to} \to \operatorname{Con}_{c(k+1)}^{\to})$. Because $S \vdash \operatorname{Con}_{c(K+1)}^{\to}$ by consistency and finite checking, $\mathsf{PA}$ induction gives $S \vdash \forall k > K\ \operatorname{Con}_{c(k)}^{\to}$, contradicting Gödel's second incompleteness theorem [G31] since $c$ is provably unbounded (the same tail-consistency contradiction used in [MAIS-A1, Proposition 4.10](../../agendas/A1/MAIS-A1.tex#L422)).
- For (3), set $p(k) := \top := (0 = 0)$. Because $S \vdash \forall k\ (\Box_{a(k)} \top \to \top)$, quantifier distribution and $A + \lambda \leq_S^{\ast} b$ yield $S \vdash \forall k > K_0\ \Box_{b(k)}(\Box_{a(k)} \top \to \top)$. Admissibility gives $S \vdash \forall k > K\ \Box_{c'(k)} \top$. Since no proof has length $0$ ($S \vdash \neg \Box_0 \top$), $S \vdash \forall k\ (\Box_{c'(k)} \top \to \neg \Box_{u(k)} \bot)$, yielding $S \vdash \forall k > K\ \operatorname{Con}_{u(k)}$ and again contradicting Gödel's second incompleteness theorem [G31]. $\square$

Part (2) gives the sharpest new phenomenon beyond the rule form: even when $a$ and $c$ are completely clean $\mathcal{B}$-terms, an upward jump in the outer budget $b$ on a nonstandard contradiction proof collapses admissibility via $\mathsf{PA}$ induction. Any characterization of admissible represented triples $(a, b, c)$ must therefore constrain the internal graphs of all three coordinates.

## Lean 4 formalization and interface consistency witnesses

[MAIS_O18_InternalLob.lean](MAIS_O18_InternalLob.lean) is a standalone Lean 4 file (pinned to Lean 4.33.1 in [lean-toolchain](lean-toolchain), zero external dependencies, `--trust=0`, zero `sorry`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only) that formalizes the abstract modal and arithmetical derivations over three axiomatic interfaces (`SufficientSystem`, `BarrierSystem`, `IntensionalSystem`) together with standalone `Nat` arithmetic lemmas.

Several steps remain in prose and are outside what Lean formally derives:

- **Concrete arithmetization of $\mathsf{PA}_{\mathrm{bin}}$.** The Lean file works over the three abstract interfaces (`SufficientSystem`, `BarrierSystem`, `IntensionalSystem`) rather than a concrete coding of Enderton's calculus and binary numerals.
- **Theorem 4's tampered budget graphs.** The computable graphs $a'$, $b'$, $c'$ and their agreement with canonical targets on standard $\mathbb{N}$ are constructed in Section 3 above. In Lean, their internal consequences enter as hypotheses (`h_ant`, `h_jump`, `h_top_ant`, `h_c_guard`) to `intensional_sensitivity_inner`, `intensional_sensitivity_outer`, and `intensional_sensitivity_output`.
- **Corollary 3a's cheap weakening.** Cheap weakening ([MAIS-A1, Lemma 3.3](../../agendas/A1/MAIS-A1.tex#L265)) is not proved from a concrete proof system in Lean. It enters `output_outer_numeric_bound` as the hypothesis `h_cheap`.
- **Corollary 3b's degree-floor bridge.** `polynomial_degree_lower_bound` is a standalone `Nat` arithmetic lemma proving $d_b \le d_0 d_c$ from $k^{d_b} < C k^{d_0 d_c}$ on a tail, with no formal Lean link connecting it to `output_outer_numeric_bound`.
- **Corollary 1b's internal arithmetic bridge.** `polynomial_budget_arithmetic` and `polynomial_budget_linear_e` are standalone `Nat` inequalities proving $k^d + C(k^d + 4\lambda_k)^e + 6\lambda_k \le (C \cdot 5^e + 7) k^{de}$ under $\lambda_k \le k$. Lifting those inequalities into internal `leSstar` certificates (`h_E_cert`, `h_a_dom`, `h_c_dom`) for `internal_bounded_lob_polynomial` lives in prose.

Part 4 of [MAIS_O18_InternalLob.lean](MAIS_O18_InternalLob.lean) also constructs explicit `sorry`-free inhabitants showing that all three axiomatic interfaces are **consistent and inhabited**:

- `kripkeSufficientModel` (a well-founded $\mathsf{GL}$ Kripke model on $(\mathbb{N}, <)$) shows `SufficientSystem` is consistent and inhabited (`sufficient_system_consistent_model`). Because `box1` discards its budget argument, this witnesses consistency and inhabitability rather than nontrivial proof-length dependence.
- `truthBarrierModel` sets `Prov p := p`, `ProvLe _ p := p`, and discards budgets in `boxS` and `box1`. Its witness `barrier_system_witness` reduces definitionally to `¬ False`, showing that `BarrierSystem` is consistent and inhabited while carrying no nontrivial proof-length content.
- `nonstandardIntensionalModel` (coherent predicates on $\mathbb{N} \oplus \mathbb{Z}$ with a nonstandard contradiction proof at $z \ge 0$) shows `IntensionalSystem` is consistent and inhabited with a nonempty class `UnboundedInS` satisfying both tail $\mathsf{PA}$ induction and Gödel's second incompleteness theorem (`intensional_system_consistent_model`).

| Paper result | Mathematical status | Lean declaration (`MaisO18.*`) and scope |
| --- | --- | --- |
| Theorem 1 (sufficient criterion) | Proved (under standing conventions) | `SufficientSystem.internal_bounded_lob_sufficient` (abstract interface) |
| Corollary 1a (two-certificate form) | Proved (under standing conventions) | `SufficientSystem.internal_bounded_lob_simplified` (abstract interface) |
| Corollary 1b (polynomial triples) | Conditional on $\mathcal{E}(m) \leq_S^{\ast} C m^e$ and $\lambda \leq_S^{\ast} k$ | `SufficientSystem.internal_bounded_lob_polynomial` (abstract `leSstar` hypotheses), `polynomial_budget_arithmetic`, `polynomial_budget_linear_e` (standalone `Nat`) |
| Corollary 1c (unguarded QD reduction) | Proved | `tail_qd_from_unguarded` (abstract interface) |
| Lemma 2.1 (pointwise length transfer) | Proved unconditionally | `BarrierSystem.pointwise_soundness_from_consistency` (abstract interface) |
| Theorem 2 (inner-vs-outer barrier) | Proved unconditionally | `BarrierSystem.inner_outer_barrier` (abstract interface) |
| Corollary 2a (empty admissible $c$) | Conditional on $\ell_S(\operatorname{Con}_n^{\to}) \le B(n)$ | `BarrierSystem.friedman_pudlak_empty_c` (abstract interface) |
| Theorem 3 (output-vs-outer barrier) | Proved unconditionally | `BarrierSystem.output_outer_barrier` (abstract interface) |
| Corollary 3a (numeric bound via weakening) | Conditional on weakening toll and $\ell_S(G_c(\overline{k}))$ bound | `BarrierSystem.output_outer_numeric_bound` (weakening enters as hypothesis `h_cheap`) |
| Corollary 3b (degree floor $d_c \ge d_b / d_0$) | Conditional on polynomial $\ell_S(G_c(\overline{k}))$ bound | `BarrierSystem.polynomial_degree_lower_bound` (standalone `Nat`, unlinked in Lean to Cor. 3a) |
| Theorem 4(1) (inner slot $a$) | Proved unconditionally | `IntensionalSystem.intensional_sensitivity_inner` (tampered $a'$ enters via `h_ant`) |
| Theorem 4(2) (outer slot $b$) | Proved unconditionally | `IntensionalSystem.intensional_sensitivity_outer` (tampered $b'$ enters via `h_jump`) |
| Theorem 4(3) (output slot $c$) | Proved unconditionally | `IntensionalSystem.intensional_sensitivity_output` (tampered $c'$ enters via `h_top_ant`, `h_c_guard`) |
| Interface consistency witnesses | Consistent and inhabited | `sufficient_system_consistent_model`, `barrier_system_witness`, `intensional_system_consistent_model` |

### Replay commands

```bash
lean --trust=0 open-problems/O18/MAIS_O18_InternalLob.lean
python3 open-problems/O18/verify.py
```

[verify.py](verify.py) enforces the pinned Lean 4.33.1 toolchain from [lean-toolchain](lean-toolchain), runs `lean --trust=0` on [MAIS_O18_InternalLob.lean](MAIS_O18_InternalLob.lean), checks that no `sorry`, `admit`, custom `axiom`, or `native_decide` appears, verifies that all 18 `#print axioms` lines use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), spot-checks finite numerical instances of Corollary 1b and Corollary 3b (its first arithmetic loop skips 54 of 108 `(d, e, C, k)` tuples at `k = 1, 2` because of its `lam_k <= k` guard, checking the remaining 54 plus 81 Corollary 3b instances for 135 checks), and lints this note for GitHub Markdown math-escaping issues and broken relative links.

## What remains open

1. **Unconditional polynomial existence for $\mathsf{PA}_{\mathrm{bin}}$.** Corollary 1b shows that polynomial triples work as soon as $\mathsf{PA}_{\mathrm{bin}}$ has a certified polynomial expansion bound $\mathcal{E}(m) \leq_S^{\ast} C m^e$ (along with $\lambda \leq_S^{\ast} k$ and term-comparison certificates). Proving that expansion certificate for $\mathsf{PA}_{\mathrm{bin}}$ is [MAIS-O12](../MAIS-O12.md) and remains open.
2. **Closing the polynomial degree gap for $c$.** For $b(k) = k^{d_b}$, Corollary 1b and Corollary 3b place the least admissible polynomial degree $d_c$ in $[d_b / d_0, e \cdot d_b]$. Tightening the upper end $e \cdot d_b$ toward $d_b$ requires smaller certified expansion degree $e$ ([MAIS-O12](../MAIS-O12.md)), while tightening the lower end $d_b / d_0$ toward $d_b$ requires sharper **upper** bounds ($d_0 \to 1$) on $\ell_S(G_c(\overline{k}))$ (for example, near-linear bounded local reflection proofs).
3. **Interaction between certified expansion bounds and finite-consistency lower bounds (open question for referee review).** Combining Corollary 1a and Corollary 1b (at $d = 1$, $b(k) = k$, $a(k) = c(k) = M k^e$ with $M = C \cdot 5^e + 7$) with Theorem 2 yields $\ell_S(\operatorname{Con}_{M k^e}^{\to}) > k$ for all sufficiently large $k$. Together with the $O(\lambda(n))$ conversion to $\operatorname{Con}_n$ and $O(\log^2 n)$ monotonicity of $\ell_S(\operatorname{Con}_n)$ between $M k^e$ and $n$, a certified expansion bound $\mathcal{E}(m) \leq_S^{\ast} C m^e$ under the standing uniform conventions of [MAIS-A1, Sections 2.2 to 2.3](../../agendas/A1/MAIS-A1.tex#L107-L164) implies $\ell_S(\operatorname{Con}_n) = \Omega(n^{1/e})$. For linear expansion ($e = 1$), this becomes $\ell_S(\operatorname{Con}_n) = \Omega(n)$, which is stronger than the unconditional $\Omega(n^\varepsilon)$ of [F79], [P86] and shaves off the $\log^2 n$ denominator of Pudlák's 1987 C-rule lower bound reported in [[P17]](../../references/P17.md). Determining whether $\mathsf{PA}_{\mathrm{bin}}$ can realize $e = 1$ under those exact uniform conventions (or whether abbreviation lookups and proof checking force at least a logarithmic factor in $\mathcal{E}$ or implication distribution) remains open.
4. **Abbreviation-depth upper bounds in $\mathsf{PA}_{\mathrm{bin}}$.** Determining whether $\ell_{\mathsf{PA}_{\mathrm{bin}}}(\operatorname{Con}_n)$ is polynomially bounded under raw-string abbreviations, or whether the polynomial upper bound requires record-level or well-formed-expression abbreviation rules, remains open.

Every admissible schedule for a bounded provability logic must now thread a two-sided corridor: stay below the finite-consistency and bounded-Gödel barriers in $b$, stay above the expansion overhead in $a$ and $c$, and certify every inequality inside $S$ on all three coordinates.

## References

- [[C19]](../../references/C19.md) A. Critch, *A parametric, resource-bounded generalization of Löb's theorem, and a robust cooperation criterion for open-source game theory*, Journal of Symbolic Logic 84 (2019), no. 4, 1368–1381. [doi:10.1017/jsl.2017.42](https://doi.org/10.1017/jsl.2017.42) · [arXiv:1602.04184](https://arxiv.org/abs/1602.04184)
- [F79] H. Friedman, *On the consistency, completeness, and correctness problems*, unpublished manuscript, Ohio State University, 1979 (summarized in [[P17]](../../references/P17.md)).
- [G31] K. Gödel, *Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I*, Monatshefte für Mathematik und Physik 38 (1931), 173–198. [doi:10.1007/BF01700692](https://doi.org/10.1007/BF01700692)
- [[S26]](../../papers/P2/) GPT 5.6 Sol, *A refutation and a repair of Critch's PBL theorem, with an application to program cooperation*, research note [MAIS-P2](../../papers/P2/), July 2026.
- [L55] M. H. Löb, *Solution of a problem of Leon Henkin*, Journal of Symbolic Logic 20 (1955), no. 2, 115–118. [doi:10.2307/2266895](https://doi.org/10.2307/2266895)
- [P86] P. Pudlák, *On the length of proofs of finitistic consistency statements in first order theories*, in: *Logic Colloquium '84* (J. B. Paris, A. J. Wilkie, and G. M. Wilmers, eds.), Studies in Logic and the Foundations of Mathematics, vol. 120, North-Holland, 1986, pp. 165–196. [doi:10.1016/S0049-237X(08)70462-2](https://doi.org/10.1016/S0049-237X(08)70462-2)
- [[P17]](../../references/P17.md) P. Pudlák, *Incompleteness in the finite domain*, Bulletin of Symbolic Logic 23 (2017), no. 4, 405–441. [doi:10.1017/bsl.2017.32](https://doi.org/10.1017/bsl.2017.32) · [arXiv:1601.01487](https://arxiv.org/abs/1601.01487)
