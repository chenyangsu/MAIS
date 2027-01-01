/-
MAIS-O18: Admissible Budgets for Internal Bounded Lob (MAIS-A1, Problem 5.1)

Standalone Lean 4 (v4.33.1) formalization with zero external dependencies,
zero `sorry`, and standard axioms only.

Main theorems formalized:
1. `internal_bounded_lob_sufficient` (Theorem 1):
   Internal-certificate sufficient criterion for the internal bounded Lob axiom
   (direct axiom-level counterpart of MAIS-P2's Repaired PBL Theorem).
2. `internal_bounded_lob_simplified` (Corollary 1a):
   Two-inequality simplification using `g = b + 4*lam`, `h = E(b + 4*lam)`,
   valid even without `lam <=*_S b`.
3. `internal_bounded_lob_polynomial`, `polynomial_budget_arithmetic`, and
   `polynomial_budget_linear_e` (Corollary 1b):
   Polynomial triples `(a, b, c)` under a certified polynomial expansion bound
   `E(m) <=*_S C * m^e`, with explicit `Nat` degree arithmetic giving equal
   degree `d` when `e = 1` and degree `d * e` in general.
4. `tail_qd_from_unguarded` (Corollary 1c):
   Variant deriving tail quantifier distribution from unguarded quantifier
   distribution plus a uniform guard-proof budget `deltaGt`.
5. `pointwise_soundness_from_consistency`, `inner_outer_barrier`, and
   `friedman_pudlak_empty_c` (Lemma 2.1, Theorem 2 & Cor. 2a):
   Pointwise proof-length transfer from consistency alone; unconditional
   impossibility when `b(k) >= ell_S(Con_{a(k)})` infinitely often; under any
   upper bound `ell_S(Con_n) <= bound n`, the admissible set of `c` is empty
   whenever `b(k) >= bound(a(k))` infinitely often.
6. `output_outer_barrier`, `output_outer_numeric_bound`, and
   `polynomial_degree_lower_bound` (Theorem 3 & Cor. 3a-3b):
   Bounded Godel-sentence barrier (Theorem 3), numeric outer-budget bound
   taking cheap weakening as the hypothesis `h_cheap` (Corollary 3a), and a
   standalone `Nat` arithmetic lemma for the polynomial degree floor
   `d_b <= d_0 * d_c` (Corollary 3b).
7. `intensional_sensitivity_inner`, `intensional_sensitivity_outer`, and
   `intensional_sensitivity_output` (Theorem 4(1)-(3)):
   All three budget slots `(a, b, c)` are individually intensionally sensitive;
   the tampered-budget constructions are carried out in the note and enter Lean
   via hypotheses (`h_ant`, `h_jump`, `h_top_ant`, `h_c_guard`).
8. `sufficient_system_consistent_model`, `barrier_system_witness`, and
   `intensional_system_consistent_model`:
   Explicit sorry-free inhabitants certifying that all three axiom interfaces
   are jointly consistent and inhabited. (`kripkeSufficientModel` and
   `truthBarrierModel` discard budgets, so they witness consistency and
   inhabitability rather than nontrivial proof-length content.)
-/

namespace MaisO18

/-! ## Part 1: Sufficient Criterion (Theorem 1, Corollaries 1a-1c) -/

/-- Axiomatic interface capturing the standing conventions of MAIS-A1 (Sections 2.2-2.3)
    and MAIS-P2 for represented budgets and bounded provability. -/
structure SufficientSystem where
  Form1 : Type
  Budget : Type
  imp1 : Form1 → Form1 → Form1
  box1 : Budget → Form1 → Form1
  leForm : Budget → Budget → Form1
  ProvForallGt : Nat → Form1 → Prop
  lam : Budget
  constB : Nat → Budget
  addB : Budget → Budget → Budget
  compE : Budget → Budget
  cS : Nat
  -- Tail monotonicity and Hilbert propositional rules under ∀ k > K
  gt_mono : ∀ {K₁ K₂ : Nat} {p : Form1}, K₁ ≤ K₂ → ProvForallGt K₁ p → ProvForallGt K₂ p
  gt_k : ∀ (K : Nat) (p q : Form1), ProvForallGt K (imp1 p (imp1 q p))
  gt_s : ∀ (K : Nat) (p q r : Form1),
    ProvForallGt K (imp1 (imp1 p (imp1 q r)) (imp1 (imp1 p q) (imp1 p r)))
  gt_mp : ∀ {K : Nat} {p q : Form1},
    ProvForallGt K (imp1 p q) → ProvForallGt K p → ProvForallGt K q
  -- Internal order arithmetic on represented budgets (PA arithmetic on <=)
  le_refl : ∀ u : Budget, ProvForallGt 0 (leForm u u)
  le_trans : ∀ {K : Nat} {u v w : Budget},
    ProvForallGt K (leForm u v) → ProvForallGt K (leForm v w) → ProvForallGt K (leForm u w)
  le_add_left : ∀ {K : Nat} {u v : Budget} (w : Budget),
    ProvForallGt K (leForm u v) → ProvForallGt K (leForm (addB w u) (addB w v))
  le_add_right : ∀ {K : Nat} {u v : Budget} (w : Budget),
    ProvForallGt K (leForm u v) → ProvForallGt K (leForm (addB u w) (addB v w))
  le_add_assoc_rl : ∀ u v w : Budget,
    ProvForallGt 0 (leForm (addB (addB u v) w) (addB u (addB v w)))
  le_add_assoc_lr : ∀ u v w : Budget,
    ProvForallGt 0 (leForm (addB u (addB v w)) (addB (addB u v) w))
  le_add_comm : ∀ u v : Budget,
    ProvForallGt 0 (leForm (addB u v) (addB v u))
  le_const_add : ∀ m n : Nat,
    ProvForallGt 0 (leForm (addB (constB m) (constB n)) (constB (m + n)))
  le_const_mono : ∀ {m n : Nat}, m ≤ n → ProvForallGt 0 (leForm (constB m) (constB n))
  -- Core modal/arithmetical principles of MAIS-A1 §2.2-2.3 and MAIS-P2
  box_mono : ∀ {K : Nat} {u v : Budget} (p : Form1),
    ProvForallGt K (leForm u v) → ProvForallGt K (imp1 (box1 u p) (box1 v p))
  imp_dist : ∀ (u v : Budget) (p q : Form1),
    ProvForallGt 0
      (imp1 (box1 u (imp1 p q))
            (imp1 (box1 v p) (box1 (addB (addB u v) (constB cS)) q)))
  inner_nec : ∀ (u : Budget) (p : Form1),
    ProvForallGt 0 (imp1 (box1 u p) (box1 (compE u) (box1 u p)))
  tail_qd : ∀ {K : Nat} {p : Form1},
    ProvForallGt K p → ∃ A : Nat, ProvForallGt K (box1 (addB (constB A) lam) p)
  param_diag : ∀ (g : Budget) (p : Form1),
    ∃ ψ : Form1,
      ProvForallGt 0 (imp1 ψ (imp1 (box1 g ψ) p)) ∧
      ProvForallGt 0 (imp1 (imp1 (box1 g ψ) p) ψ)

namespace SufficientSystem

variable (S : SufficientSystem)

/-- Repeated addition `n * u` in the budget algebra (with `0 * u = constB 0`). -/
def mulConst : Nat → S.Budget → S.Budget
  | 0, _ => S.constB 0
  | 1, u => u
  | n + 2, u => S.addB u (mulConst (n + 1) u)

/-- Internal tail dominance `u <=*_S v` (MAIS-A1 §2.3, MAIS-P2 §3). -/
def leSstar (u v : S.Budget) : Prop :=
  ∃ K : Nat, S.ProvForallGt K (S.leForm u v)

/-- Admissibility for MAIS-O18 (MAIS-A1, Problem 5.1). -/
def InternalBoundedLobAdmissible (a b c : S.Budget) : Prop :=
  ∀ p : S.Form1, ∃ K : Nat,
    S.ProvForallGt K (S.imp1 (S.box1 b (S.imp1 (S.box1 a p) p)) (S.box1 c p))

/-! ### Derived propositional combinators under `∀ k > K` -/

theorem gt_id (K : Nat) (p : S.Form1) : S.ProvForallGt K (S.imp1 p p) :=
  S.gt_mp (S.gt_mp (S.gt_s K p (S.imp1 p p) p) (S.gt_k K p (S.imp1 p p))) (S.gt_k K p p)

theorem gt_syl {K : Nat} {p q r : S.Form1}
    (h1 : S.ProvForallGt K (S.imp1 p q))
    (h2 : S.ProvForallGt K (S.imp1 q r)) :
    S.ProvForallGt K (S.imp1 p r) :=
  S.gt_mp (S.gt_mp (S.gt_s K p q r) (S.gt_mp (S.gt_k K (S.imp1 q r) p) h2)) h1

theorem gt_flip {K : Nat} {p q r : S.Form1}
    (h : S.ProvForallGt K (S.imp1 p (S.imp1 q r))) :
    S.ProvForallGt K (S.imp1 q (S.imp1 p r)) := by
  have h1 : S.ProvForallGt K (S.imp1 (S.imp1 p q) (S.imp1 p r)) :=
    S.gt_mp (S.gt_s K p q r) h
  exact S.gt_syl (S.gt_k K q p) h1

theorem gt_s_comb {K : Nat} {p q r : S.Form1}
    (h1 : S.ProvForallGt K (S.imp1 p (S.imp1 q r)))
    (h2 : S.ProvForallGt K (S.imp1 p q)) :
    S.ProvForallGt K (S.imp1 p r) :=
  S.gt_mp (S.gt_mp (S.gt_s K p q r) h1) h2

/-- The propositional syllogism tautology `(X -> Y) -> ((Y -> Z) -> (X -> Z))`. -/
theorem gt_syllogism_taut (K : Nat) (X Y Z : S.Form1) :
    S.ProvForallGt K (S.imp1 (S.imp1 X Y) (S.imp1 (S.imp1 Y Z) (S.imp1 X Z))) := by
  -- From `S`: `(Y -> Z) -> (X -> Y -> Z)` and `S` give `(Y -> Z) -> ((X -> Y) -> (X -> Z))`, then flip.
  have h_k : S.ProvForallGt K (S.imp1 (S.imp1 Y Z) (S.imp1 X (S.imp1 Y Z))) :=
    S.gt_k K (S.imp1 Y Z) X
  have h_s : S.ProvForallGt K
      (S.imp1 (S.imp1 X (S.imp1 Y Z)) (S.imp1 (S.imp1 X Y) (S.imp1 X Z))) :=
    S.gt_s K X Y Z
  exact S.gt_flip (S.gt_syl h_k h_s)

/-! ### Derived order lemmas for `leSstar` -/

theorem leSstar_refl (u : S.Budget) : S.leSstar u u :=
  ⟨0, S.le_refl u⟩

theorem leSstar_trans {u v w : S.Budget} (h1 : S.leSstar u v) (h2 : S.leSstar v w) :
    S.leSstar u w := by
  rcases h1 with ⟨K₁, h1⟩
  rcases h2 with ⟨K₂, h2⟩
  refine ⟨max K₁ K₂, S.le_trans (S.gt_mono (Nat.le_max_left K₁ K₂) h1)
                                (S.gt_mono (Nat.le_max_right K₁ K₂) h2)⟩

theorem leSstar_add {u₁ u₂ v₁ v₂ : S.Budget}
    (h1 : S.leSstar u₁ v₁) (h2 : S.leSstar u₂ v₂) :
    S.leSstar (S.addB u₁ u₂) (S.addB v₁ v₂) := by
  rcases h1 with ⟨K₁, h1⟩
  rcases h2 with ⟨K₂, h2⟩
  refine ⟨max K₁ K₂, S.le_trans
    (S.le_add_right u₂ (S.gt_mono (Nat.le_max_left K₁ K₂) h1))
    (S.le_add_left v₁ (S.gt_mono (Nat.le_max_right K₁ K₂) h2))⟩

theorem leSstar_add_assoc_rl (u v w : S.Budget) :
    S.leSstar (S.addB (S.addB u v) w) (S.addB u (S.addB v w)) :=
  ⟨0, S.le_add_assoc_rl u v w⟩

theorem leSstar_add_assoc_lr (u v w : S.Budget) :
    S.leSstar (S.addB u (S.addB v w)) (S.addB (S.addB u v) w) :=
  ⟨0, S.le_add_assoc_lr u v w⟩

theorem leSstar_add_comm (u v : S.Budget) :
    S.leSstar (S.addB u v) (S.addB v u) :=
  ⟨0, S.le_add_comm u v⟩

theorem leSstar_const_add (m n : Nat) :
    S.leSstar (S.addB (S.constB m) (S.constB n)) (S.constB (m + n)) :=
  ⟨0, S.le_const_add m n⟩

/-- Helper: `((constB A + lam) + u) + constB c <=*_S u + (constB (A + c) + lam)`. -/
theorem rearrange_1 (u : S.Budget) (A c : Nat) :
    S.leSstar (S.addB (S.addB (S.addB (S.constB A) S.lam) u) (S.constB c))
              (S.addB u (S.addB (S.constB (A + c)) S.lam)) := by
  have h1 : S.leSstar (S.addB (S.addB (S.addB (S.constB A) S.lam) u) (S.constB c))
                      (S.addB (S.addB u (S.addB (S.constB A) S.lam)) (S.constB c)) :=
    S.leSstar_add (S.leSstar_add_comm _ u) (S.leSstar_refl _)
  have h2 : S.leSstar (S.addB (S.addB u (S.addB (S.constB A) S.lam)) (S.constB c))
                      (S.addB u (S.addB (S.addB (S.constB A) S.lam) (S.constB c))) :=
    S.leSstar_add_assoc_rl _ _ _
  have h3 : S.leSstar (S.addB (S.addB (S.constB A) S.lam) (S.constB c))
                      (S.addB (S.constB (A + c)) S.lam) := by
    refine S.leSstar_trans (S.leSstar_add (S.leSstar_add_comm _ _) (S.leSstar_refl _)) ?_
    refine S.leSstar_trans (S.leSstar_add_assoc_rl _ _ _) ?_
    refine S.leSstar_trans (S.leSstar_add (S.leSstar_refl _) (S.leSstar_const_add A c)) ?_
    exact S.leSstar_add_comm _ _
  exact S.leSstar_trans h1 (S.leSstar_trans h2 (S.leSstar_add (S.leSstar_refl u) h3))

/-- Helper: `((u + (constB A + lam)) + v) + constB c <=*_S (u + v) + (constB (A + c) + lam)`. -/
theorem rearrange_2 (u v : S.Budget) (A c : Nat) :
    S.leSstar (S.addB (S.addB (S.addB u (S.addB (S.constB A) S.lam)) v) (S.constB c))
              (S.addB (S.addB u v) (S.addB (S.constB (A + c)) S.lam)) := by
  have h1 : S.leSstar (S.addB (S.addB u (S.addB (S.constB A) S.lam)) v)
                      (S.addB (S.addB u v) (S.addB (S.constB A) S.lam)) := by
    refine S.leSstar_trans (S.leSstar_add_assoc_rl _ _ _) ?_
    refine S.leSstar_trans (S.leSstar_add (S.leSstar_refl u) (S.leSstar_add_comm _ v)) ?_
    exact S.leSstar_add_assoc_lr _ _ _
  have h2 := S.leSstar_add h1 (S.leSstar_refl (S.constB c))
  have h3 : S.leSstar (S.addB (S.addB (S.addB u v) (S.addB (S.constB A) S.lam)) (S.constB c))
                      (S.addB (S.addB u v) (S.addB (S.addB (S.constB A) S.lam) (S.constB c))) :=
    S.leSstar_add_assoc_rl _ _ _
  have h4 : S.leSstar (S.addB (S.addB (S.constB A) S.lam) (S.constB c))
                      (S.addB (S.constB (A + c)) S.lam) := by
    refine S.leSstar_trans (S.leSstar_add (S.leSstar_add_comm _ _) (S.leSstar_refl _)) ?_
    refine S.leSstar_trans (S.leSstar_add_assoc_rl _ _ _) ?_
    refine S.leSstar_trans (S.leSstar_add (S.leSstar_refl _) (S.leSstar_const_add A c)) ?_
    exact S.leSstar_add_comm _ _
  exact S.leSstar_trans h2 (S.leSstar_trans h3 (S.leSstar_add (S.leSstar_refl _) h4))

/-- Helper: `((constB A4 + lam) + (constB A3 + lam)) + constB c <=*_S constB (A4 + A3 + c) + 2*lam`. -/
theorem rearrange_two_lam (A4 A3 c : Nat) :
    S.leSstar (S.addB (S.addB (S.addB (S.constB A4) S.lam) (S.addB (S.constB A3) S.lam)) (S.constB c))
              (S.addB (S.constB (A4 + A3 + c)) (S.mulConst 2 S.lam)) := by
  change S.leSstar _ (S.addB (S.constB (A4 + A3 + c)) (S.addB S.lam S.lam))
  have h1 : S.leSstar (S.addB (S.addB (S.constB A4) S.lam) (S.addB (S.constB A3) S.lam))
                      (S.addB (S.constB (A4 + A3)) (S.addB S.lam S.lam)) := by
    refine S.leSstar_trans (S.leSstar_add_assoc_rl _ _ _) ?_
    refine S.leSstar_trans (S.leSstar_add (S.leSstar_refl _) (S.leSstar_add_assoc_lr _ _ _)) ?_
    refine S.leSstar_trans (S.leSstar_add (S.leSstar_refl _) (S.leSstar_add (S.leSstar_add_comm _ _) (S.leSstar_refl _))) ?_
    refine S.leSstar_trans (S.leSstar_add (S.leSstar_refl _) (S.leSstar_add_assoc_rl _ _ _)) ?_
    refine S.leSstar_trans (S.leSstar_add_assoc_lr _ _ _) ?_
    exact S.leSstar_add (S.leSstar_const_add A4 A3) (S.leSstar_refl _)
  have h2 := S.leSstar_add h1 (S.leSstar_refl (S.constB c))
  refine S.leSstar_trans h2 ?_
  refine S.leSstar_trans (S.leSstar_add (S.leSstar_add_comm _ _) (S.leSstar_refl _)) ?_
  refine S.leSstar_trans (S.leSstar_add_assoc_rl _ _ _) ?_
  refine S.leSstar_trans (S.leSstar_add (S.leSstar_refl _) (S.leSstar_const_add (A4 + A3) c)) ?_
  exact S.leSstar_add_comm _ _

/-- Helper: `((constB A + 2*lam) + b) + constB c <=*_S b + (constB (A + c) + 2*lam)`. -/
theorem rearrange_b_two_lam (b : S.Budget) (A c : Nat) :
    S.leSstar (S.addB (S.addB (S.addB (S.constB A) (S.mulConst 2 S.lam)) b) (S.constB c))
              (S.addB b (S.addB (S.constB (A + c)) (S.mulConst 2 S.lam))) := by
  have h1 := S.leSstar_add (S.leSstar_add_comm (S.addB (S.constB A) (S.mulConst 2 S.lam)) b)
                           (S.leSstar_refl (S.constB c))
  have h2 := S.leSstar_add_assoc_rl b (S.addB (S.constB A) (S.mulConst 2 S.lam)) (S.constB c)
  have h3 : S.leSstar (S.addB (S.addB (S.constB A) (S.mulConst 2 S.lam)) (S.constB c))
                      (S.addB (S.constB (A + c)) (S.mulConst 2 S.lam)) := by
    refine S.leSstar_trans (S.leSstar_add (S.leSstar_add_comm _ _) (S.leSstar_refl _)) ?_
    refine S.leSstar_trans (S.leSstar_add_assoc_rl _ _ _) ?_
    refine S.leSstar_trans (S.leSstar_add (S.leSstar_refl _) (S.leSstar_const_add A c)) ?_
    exact S.leSstar_add_comm _ _
  exact S.leSstar_trans h1 (S.leSstar_trans h2 (S.leSstar_add (S.leSstar_refl b) h3))

/-- Helper: `((constB A2 + lam) + (b + (constB A5 + 2*lam))) + constB c <=*_S b + (constB (A2 + A5 + c) + 3*lam)`. -/
theorem rearrange_b_three_lam (b : S.Budget) (A2 A5 c : Nat) :
    S.leSstar (S.addB (S.addB (S.addB (S.constB A2) S.lam)
                              (S.addB b (S.addB (S.constB A5) (S.mulConst 2 S.lam))))
                      (S.constB c))
              (S.addB b (S.addB (S.constB (A2 + A5 + c)) (S.mulConst 3 S.lam))) := by
  change S.leSstar _ (S.addB b (S.addB (S.constB (A2 + A5 + c)) (S.addB S.lam (S.addB S.lam S.lam))))
  have h1 : S.leSstar
      (S.addB (S.addB (S.constB A2) S.lam) (S.addB b (S.addB (S.constB A5) (S.addB S.lam S.lam))))
      (S.addB b (S.addB (S.addB (S.constB A2) S.lam) (S.addB (S.constB A5) (S.addB S.lam S.lam)))) := by
    refine S.leSstar_trans (S.leSstar_add_assoc_lr _ _ _) ?_
    refine S.leSstar_trans (S.leSstar_add (S.leSstar_add_comm _ b) (S.leSstar_refl _)) ?_
    exact S.leSstar_add_assoc_rl _ _ _
  have h2 : S.leSstar
      (S.addB (S.addB (S.constB A2) S.lam) (S.addB (S.constB A5) (S.addB S.lam S.lam)))
      (S.addB (S.constB (A2 + A5)) (S.addB S.lam (S.addB S.lam S.lam))) := by
    refine S.leSstar_trans (S.leSstar_add_assoc_rl _ _ _) ?_
    refine S.leSstar_trans (S.leSstar_add (S.leSstar_refl _) (S.leSstar_add_assoc_lr _ _ _)) ?_
    refine S.leSstar_trans (S.leSstar_add (S.leSstar_refl _) (S.leSstar_add (S.leSstar_add_comm _ _) (S.leSstar_refl _))) ?_
    refine S.leSstar_trans (S.leSstar_add (S.leSstar_refl _) (S.leSstar_add_assoc_rl _ _ _)) ?_
    refine S.leSstar_trans (S.leSstar_add_assoc_lr _ _ _) ?_
    exact S.leSstar_add (S.leSstar_const_add A2 A5) (S.leSstar_refl _)
  have h3 := S.leSstar_trans h1 (S.leSstar_add (S.leSstar_refl b) h2)
  have h4 := S.leSstar_add h3 (S.leSstar_refl (S.constB c))
  refine S.leSstar_trans h4 ?_
  refine S.leSstar_trans (S.leSstar_add_assoc_rl b _ _) ?_
  apply S.leSstar_add (S.leSstar_refl b)
  refine S.leSstar_trans (S.leSstar_add (S.leSstar_add_comm _ _) (S.leSstar_refl _)) ?_
  refine S.leSstar_trans (S.leSstar_add_assoc_rl _ _ _) ?_
  refine S.leSstar_trans (S.leSstar_add (S.leSstar_refl _) (S.leSstar_const_add (A2 + A5) c)) ?_
  exact S.leSstar_add_comm _ _

/-- Helper: `((b + (constB A5 + 2*lam)) + h) + constB c <=*_S (b + h) + (constB (A5 + c) + 2*lam)`. -/
theorem rearrange_bh_two_lam (b h : S.Budget) (A5 c : Nat) :
    S.leSstar (S.addB (S.addB (S.addB b (S.addB (S.constB A5) (S.mulConst 2 S.lam))) h) (S.constB c))
              (S.addB (S.addB b h) (S.addB (S.constB (A5 + c)) (S.mulConst 2 S.lam))) := by
  have h1 : S.leSstar (S.addB (S.addB b (S.addB (S.constB A5) (S.mulConst 2 S.lam))) h)
                      (S.addB (S.addB b h) (S.addB (S.constB A5) (S.mulConst 2 S.lam))) := by
    refine S.leSstar_trans (S.leSstar_add_assoc_rl _ _ _) ?_
    refine S.leSstar_trans (S.leSstar_add (S.leSstar_refl b) (S.leSstar_add_comm _ h)) ?_
    exact S.leSstar_add_assoc_lr _ _ _
  have h2 := S.leSstar_add h1 (S.leSstar_refl (S.constB c))
  refine S.leSstar_trans h2 ?_
  refine S.leSstar_trans (S.leSstar_add_assoc_rl _ _ _) ?_
  apply S.leSstar_add (S.leSstar_refl _)
  refine S.leSstar_trans (S.leSstar_add (S.leSstar_add_comm _ _) (S.leSstar_refl _)) ?_
  refine S.leSstar_trans (S.leSstar_add_assoc_rl _ _ _) ?_
  refine S.leSstar_trans (S.leSstar_add (S.leSstar_refl _) (S.leSstar_const_add A5 c)) ?_
  exact S.leSstar_add_comm _ _

/-- Theorem 1 (Internal-certificate sufficient criterion for MAIS-O18).
    Direct axiom-level analogue of MAIS-P2's Repaired PBL Theorem. -/
theorem internal_bounded_lob_sufficient
    (a b c g h : S.Budget)
    (h_bg : ∀ A : Nat, S.leSstar (S.addB b (S.addB (S.constB A) (S.mulConst 3 S.lam))) g)
    (h_Eg : S.leSstar (S.compE g) h)
    (h_a  : ∀ A : Nat, S.leSstar (S.addB (S.addB g h) (S.addB (S.constB A) S.lam)) a)
    (h_c  : ∀ A : Nat, S.leSstar (S.addB (S.addB b h) (S.addB (S.constB A) (S.mulConst 2 S.lam))) c) :
    S.InternalBoundedLobAdmissible a b c := by
  intro p
  -- Step 0: Parametric diagonal fixed point ψ(k) <-> (Box_{g(k)} ψ(k) -> p(k))
  rcases S.param_diag g p with ⟨ψ, h_fwd, h_bwd⟩
  rcases S.tail_qd h_fwd with ⟨A₁, h_qd_fwd⟩
  rcases S.tail_qd h_bwd with ⟨A₂, h_qd_bwd⟩
  -- Step A: Uniformly prove Box_{g(k)} ψ(k) -> Box_{a(k)} p(k) on a provable tail K₀
  have h_stepA_le1 := S.rearrange_1 g A₁ S.cS
  have h_stepA_le2 := S.leSstar_trans (S.rearrange_2 g h (A₁ + S.cS) S.cS) (h_a (A₁ + S.cS + S.cS))
  rcases h_stepA_le1 with ⟨K_r1, h_r1⟩
  rcases h_Eg with ⟨K_Eg, h_Eg_pf⟩
  rcases h_stepA_le2 with ⟨K_a, h_a_pf⟩
  let K₀ := max (max K_r1 K_Eg) K_a
  have h_K_r1 : K_r1 ≤ K₀ := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have h_K_Eg : K_Eg ≤ K₀ := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have h_K_a  : K_a  ≤ K₀ := Nat.le_max_right _ _
  have h_g_to_imp :
      S.ProvForallGt K₀
        (S.imp1 (S.box1 g ψ)
                (S.box1 (S.addB g (S.addB (S.constB (A₁ + S.cS)) S.lam)) (S.imp1 (S.box1 g ψ) p))) := by
    have h_dist := S.gt_mp
      (S.gt_mono (Nat.zero_le K₀) (S.imp_dist (S.addB (S.constB A₁) S.lam) g ψ (S.imp1 (S.box1 g ψ) p)))
      (S.gt_mono (Nat.zero_le K₀) h_qd_fwd)
    exact S.gt_syl h_dist (S.box_mono _ (S.gt_mono h_K_r1 h_r1))
  have h_g_to_boxh :
      S.ProvForallGt K₀ (S.imp1 (S.box1 g ψ) (S.box1 h (S.box1 g ψ))) :=
    S.gt_syl (S.gt_mono (Nat.zero_le K₀) (S.inner_nec g ψ))
             (S.box_mono _ (S.gt_mono h_K_Eg h_Eg_pf))
  have h_stepA : S.ProvForallGt K₀ (S.imp1 (S.box1 g ψ) (S.box1 a p)) := by
    have h_d2 := S.gt_mono (Nat.zero_le K₀)
      (S.imp_dist (S.addB g (S.addB (S.constB (A₁ + S.cS)) S.lam)) h (S.box1 g ψ) p)
    have h_comb := S.gt_s_comb (S.gt_syl h_g_to_imp h_d2) h_g_to_boxh
    exact S.gt_syl h_comb (S.box_mono _ (S.gt_mono h_K_a h_a_pf))
  -- Step B: Move Step A inside the outer box via tail quantifier distribution
  rcases S.tail_qd h_stepA with ⟨A₃, h_qd_stepA⟩
  have h_syl_taut := S.gt_syllogism_taut 0 (S.box1 g ψ) (S.box1 a p) p
  rcases S.tail_qd h_syl_taut with ⟨A₄, h_qd_syl⟩
  -- Combine syllogism tautology with boxed Step A
  have h_r_2lam := S.rearrange_two_lam A₄ A₃ S.cS
  rcases h_r_2lam with ⟨K_2l, h_2l_pf⟩
  have h_r_b2l := S.rearrange_b_two_lam b (A₄ + A₃ + S.cS) S.cS
  rcases h_r_b2l with ⟨K_b2l, h_b2l_pf⟩
  let A₅ := A₄ + A₃ + S.cS + S.cS
  let K₁ := max (max K₀ K_2l) K_b2l
  have h_K0_1  : K₀ ≤ K₁ := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have h_K2l_1 : K_2l ≤ K₁ := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have h_Kb2_1 : K_b2l ≤ K₁ := Nat.le_max_right _ _
  have h_box_chain :
      S.ProvForallGt K₁
        (S.box1 (S.addB (S.constB (A₄ + A₃ + S.cS)) (S.mulConst 2 S.lam))
                (S.imp1 (S.imp1 (S.box1 a p) p) (S.imp1 (S.box1 g ψ) p))) := by
    have h_d := S.gt_mp
      (S.gt_mono (Nat.zero_le K₁)
        (S.imp_dist (S.addB (S.constB A₄) S.lam) (S.addB (S.constB A₃) S.lam)
          (S.imp1 (S.box1 g ψ) (S.box1 a p))
          (S.imp1 (S.imp1 (S.box1 a p) p) (S.imp1 (S.box1 g ψ) p))))
      (S.gt_mono (Nat.zero_le K₁) h_qd_syl)
    have h_step := S.gt_mp h_d (S.gt_mono h_K0_1 h_qd_stepA)
    exact S.gt_mp (S.box_mono _ (S.gt_mono h_K2l_1 h_2l_pf)) h_step
  -- From hypothesis Box_b(Box_a p -> p), obtain Box_{b + A5 + 2*lam}(Box_g ψ -> p)
  have h_eq4 :
      S.ProvForallGt K₁
        (S.imp1 (S.box1 b (S.imp1 (S.box1 a p) p))
                (S.box1 (S.addB b (S.addB (S.constB A₅) (S.mulConst 2 S.lam)))
                        (S.imp1 (S.box1 g ψ) p))) := by
    have h_d := S.gt_mp
      (S.gt_mono (Nat.zero_le K₁)
        (S.imp_dist (S.addB (S.constB (A₄ + A₃ + S.cS)) (S.mulConst 2 S.lam)) b
          (S.imp1 (S.box1 a p) p) (S.imp1 (S.box1 g ψ) p)))
      h_box_chain
    exact S.gt_syl h_d (S.box_mono _ (S.gt_mono h_Kb2_1 h_b2l_pf))
  -- Step C: Close the loop via backward diagonal half and bounded inner necessitation
  let A₆ := A₂ + A₅ + S.cS
  have h_to_g := S.leSstar_trans (S.rearrange_b_three_lam b A₂ A₅ S.cS) (h_bg A₆)
  rcases h_to_g with ⟨K_g, h_g_pf⟩
  have h_to_c := S.leSstar_trans (S.rearrange_bh_two_lam b h A₅ S.cS) (h_c (A₅ + S.cS))
  rcases h_to_c with ⟨K_c, h_c_pf⟩
  let K_fin := max (max K₁ K_g) K_c
  have h_K1_f : K₁ ≤ K_fin := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have h_Kg_f : K_g ≤ K_fin := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have h_Kc_f : K_c ≤ K_fin := Nat.le_max_right _ _
  have h_Keg_f : K_Eg ≤ K_fin := Nat.le_trans h_K_Eg (Nat.le_trans h_K0_1 h_K1_f)
  -- Derive Box_b(Box_a p -> p) -> Box_g ψ
  have h_hyp_to_boxg :
      S.ProvForallGt K_fin
        (S.imp1 (S.box1 b (S.imp1 (S.box1 a p) p)) (S.box1 g ψ)) := by
    have h_d := S.gt_mp
      (S.gt_mono (Nat.zero_le K_fin)
        (S.imp_dist (S.addB (S.constB A₂) S.lam)
          (S.addB b (S.addB (S.constB A₅) (S.mulConst 2 S.lam)))
          (S.imp1 (S.box1 g ψ) p) ψ))
      (S.gt_mono (Nat.zero_le K_fin) h_qd_bwd)
    exact S.gt_syl (S.gt_syl (S.gt_mono h_K1_f h_eq4) h_d)
                   (S.box_mono _ (S.gt_mono h_Kg_f h_g_pf))
  -- Derive Box_b(Box_a p -> p) -> Box_h Box_g ψ
  have h_hyp_to_boxh :
      S.ProvForallGt K_fin
        (S.imp1 (S.box1 b (S.imp1 (S.box1 a p) p)) (S.box1 h (S.box1 g ψ))) :=
    S.gt_syl h_hyp_to_boxg
      (S.gt_syl (S.gt_mono (Nat.zero_le K_fin) (S.inner_nec g ψ))
                (S.box_mono _ (S.gt_mono h_Keg_f h_Eg_pf)))
  -- Combine h_eq4 and h_hyp_to_boxh by implication distribution and enlarge to c
  have h_final :
      S.ProvForallGt K_fin
        (S.imp1 (S.box1 b (S.imp1 (S.box1 a p) p)) (S.box1 c p)) := by
    have h_d := S.gt_mono (Nat.zero_le K_fin)
      (S.imp_dist (S.addB b (S.addB (S.constB A₅) (S.mulConst 2 S.lam))) h (S.box1 g ψ) p)
    have h_comb := S.gt_s_comb (S.gt_syl (S.gt_mono h_K1_f h_eq4) h_d) h_hyp_to_boxh
    exact S.gt_syl h_comb (S.box_mono _ (S.gt_mono h_Kc_f h_c_pf))
  exact ⟨K_fin, h_final⟩

/-- Corollary 1a (Simplified two-certificate criterion, valid even without `lam <=*_S b`).
    Requires only that `lam` provably dominates every standard constant `A`. -/
theorem internal_bounded_lob_simplified
    (h_lam_unb : ∀ A : Nat, S.leSstar (S.constB A) S.lam)
    (a b c : S.Budget)
    (h_a : S.leSstar (S.addB (S.addB b (S.compE (S.addB b (S.mulConst 4 S.lam))))
                             (S.mulConst 6 S.lam)) a)
    (h_c : S.leSstar (S.addB (S.addB b (S.compE (S.addB b (S.mulConst 4 S.lam))))
                             (S.mulConst 3 S.lam)) c) :
    S.InternalBoundedLobAdmissible a b c := by
  let g := S.addB b (S.mulConst 4 S.lam)
  let h := S.compE g
  apply S.internal_bounded_lob_sufficient a b c g h
  · intro A
    -- b + (constB A + 3*lam) <=*_S b + 4*lam
    change S.leSstar (S.addB b (S.addB (S.constB A) (S.mulConst 3 S.lam)))
                     (S.addB b (S.addB S.lam (S.mulConst 3 S.lam)))
    exact S.leSstar_add (S.leSstar_refl b) (S.leSstar_add (h_lam_unb A) (S.leSstar_refl _))
  · exact S.leSstar_refl h
  · intro A
    -- ((b + 4*lam) + h) + (constB A + lam) <=*_S (b + h) + 6*lam <=*_S a
    have h1 : S.leSstar (S.addB (S.constB A) S.lam) (S.mulConst 2 S.lam) := by
      change S.leSstar (S.addB (S.constB A) S.lam) (S.addB S.lam S.lam)
      exact S.leSstar_add (h_lam_unb A) (S.leSstar_refl S.lam)
    have h2 : S.leSstar (S.addB (S.addB (S.addB b (S.mulConst 4 S.lam)) h)
                                (S.addB (S.constB A) S.lam))
                        (S.addB (S.addB b h) (S.mulConst 6 S.lam)) := by
      have step1 : S.leSstar (S.addB (S.addB b (S.mulConst 4 S.lam)) h)
                             (S.addB (S.addB b h) (S.mulConst 4 S.lam)) := by
        refine S.leSstar_trans (S.leSstar_add_assoc_rl _ _ _) ?_
        refine S.leSstar_trans (S.leSstar_add (S.leSstar_refl b) (S.leSstar_add_comm _ h)) ?_
        exact S.leSstar_add_assoc_lr _ _ _
      have step2 := S.leSstar_add step1 h1
      refine S.leSstar_trans step2 ?_
      refine S.leSstar_trans (S.leSstar_add_assoc_rl _ _ _) ?_
      apply S.leSstar_add (S.leSstar_refl _)
      -- 4*lam + 2*lam <= 6*lam
      change S.leSstar (S.addB (S.addB S.lam (S.addB S.lam (S.addB S.lam S.lam))) (S.addB S.lam S.lam))
                       (S.addB S.lam (S.addB S.lam (S.addB S.lam (S.addB S.lam (S.addB S.lam S.lam)))))
      refine S.leSstar_trans (S.leSstar_add_assoc_rl _ _ _) ?_
      apply S.leSstar_add (S.leSstar_refl _)
      refine S.leSstar_trans (S.leSstar_add_assoc_rl _ _ _) ?_
      apply S.leSstar_add (S.leSstar_refl _)
      refine S.leSstar_trans (S.leSstar_add_assoc_rl _ _ _) ?_
      exact S.leSstar_refl _
    exact S.leSstar_trans h2 h_a
  · intro A
    -- (b + h) + (constB A + 2*lam) <=*_S (b + h) + 3*lam <=*_S c
    have h1 : S.leSstar (S.addB (S.constB A) (S.mulConst 2 S.lam)) (S.mulConst 3 S.lam) := by
      change S.leSstar (S.addB (S.constB A) (S.mulConst 2 S.lam))
                       (S.addB S.lam (S.mulConst 2 S.lam))
      exact S.leSstar_add (h_lam_unb A) (S.leSstar_refl _)
    exact S.leSstar_trans (S.leSstar_add (S.leSstar_refl _) h1) h_c

/-- Corollary 1b (Polynomial triples under a certified polynomial expansion bound):
    Given `b`, a certified upper bound `E(g) <=*_S eBound`, and polynomial dominance
    certificates into `a` and `c`, `(a, b, c)` is admissible. In particular, when
    `b(k) = k^d` (`d >= 1`), `lam <=*_S k`, and `E(m) <=*_S C * m^e` (`C, e >= 1`),
    `polynomial_budget_arithmetic` below verifies `g = k^d + 4*lam <= 5*k^d` and
    `k^d + C * (k^d + 4*lam)^e + 6*lam <= (C * 5^e + 7) * k^(d*e)`, so
    `a(k) = c(k) = (C * 5^e + 7) * k^(d*e)` is admissible (equal degree `d` if `e = 1`),
    once those `Nat` inequalities are formalized internally as `leSstar` certificates. -/
theorem internal_bounded_lob_polynomial
    (h_lam_unb : ∀ A : Nat, S.leSstar (S.constB A) S.lam)
    (b a c eBound : S.Budget)
    (h_E_cert : S.leSstar (S.compE (S.addB b (S.mulConst 4 S.lam))) eBound)
    (h_a_dom  : S.leSstar (S.addB (S.addB b eBound) (S.mulConst 6 S.lam)) a)
    (h_c_dom  : S.leSstar (S.addB (S.addB b eBound) (S.mulConst 3 S.lam)) c) :
    S.InternalBoundedLobAdmissible a b c := by
  apply S.internal_bounded_lob_simplified h_lam_unb a b c
  · exact S.leSstar_trans
      (S.leSstar_add (S.leSstar_add (S.leSstar_refl b) h_E_cert) (S.leSstar_refl _))
      h_a_dom
  · exact S.leSstar_trans
      (S.leSstar_add (S.leSstar_add (S.leSstar_refl b) h_E_cert) (S.leSstar_refl _))
      h_c_dom

end SufficientSystem

/-- Explicit `Nat` arithmetic verification for Corollary 1b:
    when `b(k) = k^d` (`d >= 1`), `lam(k) <= k`, and `E(m) <= C * m^e` (`e >= 1`),
    the required budget `b(k) + E(b(k) + 4*lam(k)) + 6*lam(k)` is bounded by
    `(C * 5^e + 7) * k^(d*e)` for all `k >= 1`. In particular, for `e = 1`,
    all three budgets `(a, b, c)` have the same degree `d`. -/
theorem polynomial_budget_arithmetic
    (d e C k lam_k : Nat) (hd : 1 ≤ d) (he : 1 ≤ e) (hk : 1 ≤ k) (hlam : lam_k ≤ k) :
    k ^ d + C * (k ^ d + 4 * lam_k) ^ e + 6 * lam_k ≤ (C * 5 ^ e + 7) * k ^ (d * e) := by
  have hk_le_kd : k ≤ k ^ d := by
    have h1 : k ^ 1 ≤ k ^ d := Nat.pow_le_pow_right hk hd
    simpa [Nat.pow_one] using h1
  have hlam_le_kd : lam_k ≤ k ^ d := Nat.le_trans hlam hk_le_kd
  have hkd_le_kde : k ^ d ≤ k ^ (d * e) := by
    have hde : d ≤ d * e := by
      have := Nat.mul_le_mul_left d he
      simpa [Nat.mul_one] using this
    exact Nat.pow_le_pow_right hk hde
  have hg_le : k ^ d + 4 * lam_k ≤ 5 * k ^ d := by
    have h4 : 4 * lam_k ≤ 4 * k ^ d := Nat.mul_le_mul_left 4 hlam_le_kd
    have h5 : k ^ d + 4 * k ^ d = 5 * k ^ d := by omega
    exact Nat.le_trans (Nat.add_le_add_left h4 _) (Nat.le_of_eq h5)
  have hg_pow : (k ^ d + 4 * lam_k) ^ e ≤ 5 ^ e * k ^ (d * e) := by
    have h1 : (k ^ d + 4 * lam_k) ^ e ≤ (5 * k ^ d) ^ e := Nat.pow_le_pow_left hg_le e
    rw [Nat.mul_pow, ← Nat.pow_mul] at h1
    exact h1
  have hE_le : C * (k ^ d + 4 * lam_k) ^ e ≤ C * 5 ^ e * k ^ (d * e) := by
    have h1 := Nat.mul_le_mul_left C hg_pow
    rwa [← Nat.mul_assoc] at h1
  have h6lam_le : 6 * lam_k ≤ 6 * k ^ (d * e) :=
    Nat.mul_le_mul_left 6 (Nat.le_trans hlam_le_kd hkd_le_kde)
  have hsum : k ^ d + C * (k ^ d + 4 * lam_k) ^ e + 6 * lam_k ≤
      k ^ (d * e) + C * 5 ^ e * k ^ (d * e) + 6 * k ^ (d * e) :=
    Nat.add_le_add (Nat.add_le_add hkd_le_kde hE_le) h6lam_le
  have hrhs : k ^ (d * e) + C * 5 ^ e * k ^ (d * e) + 6 * k ^ (d * e) =
      (C * 5 ^ e + 7) * k ^ (d * e) := by
    rw [Nat.add_mul]
    have h1 : k ^ (d * e) + C * 5 ^ e * k ^ (d * e) + 6 * k ^ (d * e) =
        C * 5 ^ e * k ^ (d * e) + (k ^ (d * e) + 6 * k ^ (d * e)) := by omega
    rw [h1]
    have h2 : k ^ (d * e) + 6 * k ^ (d * e) = 7 * k ^ (d * e) := by omega
    rw [h2]
  exact Nat.le_trans hsum (Nat.le_of_eq hrhs)

/-- Special case `e = 1`: linear expansion yields equal-degree `(d, d, d)` polynomial budgets. -/
theorem polynomial_budget_linear_e
    (d C k lam_k : Nat) (hd : 1 ≤ d) (hk : 1 ≤ k) (hlam : lam_k ≤ k) :
    k ^ d + C * (k ^ d + 4 * lam_k) + 6 * lam_k ≤ (C * 5 + 7) * k ^ d := by
  have h := polynomial_budget_arithmetic d 1 C k lam_k hd (Nat.le_refl 1) hk hlam
  simpa [Nat.pow_one, Nat.mul_one] using h

/-! ### Corollary 1c: Deriving tail quantifier distribution from unguarded QD + guard budget -/

/-- If a system only provides unguarded quantifier distribution `∀ k, φ(k)` plus a
    uniform proof budget `deltaGt K` for the guard `k > K`, then tail quantifier
    distribution holds at budget `A + (lam + deltaGt K)`. -/
theorem tail_qd_from_unguarded
    {Form1 Budget : Type}
    (imp1 : Form1 → Form1 → Form1)
    (box1 : Budget → Form1 → Form1)
    (gtForm : Nat → Form1)
    (ProvForall : Form1 → Prop)
    (ProvForallGt : Nat → Form1 → Prop)
    (lam : Budget)
    (constB : Nat → Budget)
    (addB : Budget → Budget → Budget)
    (cS : Nat)
    (gt_iff_imp : ∀ K p, ProvForallGt K p → ProvForall (imp1 (gtForm K) p))
    (weaken : ∀ K p, ProvForall p → ProvForallGt K p)
    (gt_mp : ∀ {K p q}, ProvForallGt K (imp1 p q) → ProvForallGt K p → ProvForallGt K q)
    (unguarded_qd : ∀ p, ProvForall p → ∃ A, ProvForall (box1 (addB (constB A) lam) p))
    (imp_dist : ∀ u v p q,
      ProvForall (imp1 (box1 u (imp1 p q))
                       (imp1 (box1 v p) (box1 (addB (addB u v) (constB cS)) q))))
    (deltaGt : Nat → Budget)
    (h_guard : ∀ K, ProvForallGt K (box1 (deltaGt K) (gtForm K)))
    (K : Nat) (p : Form1) (hp : ProvForallGt K p) :
    ∃ A : Nat, ProvForallGt K (box1 (addB (addB (addB (constB A) lam) (deltaGt K)) (constB cS)) p) := by
  have h_imp := gt_iff_imp K p hp
  rcases unguarded_qd _ h_imp with ⟨A, h_box_imp⟩
  refine ⟨A, ?_⟩
  have h1 := weaken K _ (imp_dist (addB (constB A) lam) (deltaGt K) (gtForm K) p)
  have h2 := gt_mp h1 (weaken K _ h_box_imp)
  exact gt_mp h2 (h_guard K)


/-! ## Part 2: Unconditional Impossibility Barriers (Lemma 2.1, Theorems 2 & 3) -/

/-- Minimal interface for the unconditional impossibility barriers (Lemma 2.1,
    Theorems 2 and 3). Only consistency, specialization, bounded Sigma_1
    completeness, and finite checking are needed; no Sigma_1-soundness assumption
    is used. -/
structure BarrierSystem where
  Sent : Type
  Form1 : Type
  Budget : Type
  botS : Sent
  impS : Sent → Sent → Sent
  boxS : Nat → Sent → Sent
  bot1 : Form1
  imp1 : Form1 → Form1 → Form1
  box1 : Budget → Form1 → Form1
  inst : Form1 → Nat → Sent
  eval : Budget → Nat → Nat
  Prov : Sent → Prop
  ProvLe : Nat → Sent → Prop
  ProvForallGt : Nat → Form1 → Prop
  -- Basic consistency and proof-length soundness
  consistent : ¬ Prov botS
  provLe_sound : ∀ {m φ}, ProvLe m φ → Prov φ
  provLe_mono : ∀ {m₁ m₂ φ}, m₁ ≤ m₂ → ProvLe m₁ φ → ProvLe m₂ φ
  prov_mp : ∀ {φ ψ}, Prov (impS φ ψ) → Prov φ → Prov ψ
  -- Instantiation commutes with syntax and specializes universal tail theorems
  spec : ∀ {K p}, ProvForallGt K p → ∀ k, K < k → Prov (inst p k)
  inst_bot : ∀ k, inst bot1 k = botS
  inst_imp : ∀ p q k, inst (imp1 p q) k = impS (inst p k) (inst q k)
  inst_box : ∀ b p k, inst (box1 b p) k = boxS (eval b k) (inst p k)
  -- Bounded provability verification (Sigma_1-completeness + finite check)
  sigma1_box : ∀ {m φ}, ProvLe m φ → Prov (boxS m φ)
  finite_check : ∀ {m φ}, ¬ ProvLe m φ → Prov (impS (boxS m φ) botS)

namespace BarrierSystem

variable (S : BarrierSystem)

def Admissible (a b c : S.Budget) : Prop :=
  ∀ p : S.Form1, ∃ K : Nat,
    S.ProvForallGt K (S.imp1 (S.box1 b (S.imp1 (S.box1 a p) p)) (S.box1 c p))

/-- Lemma 2.1 (Pointwise proof-length transfer from consistency alone):
    Admissibility implies that for every `p` and all large standard `k`,
    a `<= b(k)` proof of `Box_{a(k)} p(k) -> p(k)` forces a `<= c(k)` proof of `p(k)`. -/
theorem pointwise_soundness_from_consistency
    {a b c : S.Budget} (h_adm : S.Admissible a b c) (p : S.Form1) :
    ∃ K : Nat, ∀ k, K < k →
      S.ProvLe (S.eval b k) (S.impS (S.boxS (S.eval a k) (S.inst p k)) (S.inst p k)) →
      S.ProvLe (S.eval c k) (S.inst p k) := by
  rcases h_adm p with ⟨K, hK⟩
  refine ⟨K, fun k hk h_ant_le => ?_⟩
  have h_inst := S.spec hK k hk
  rw [S.inst_imp, S.inst_box, S.inst_imp, S.inst_box, S.inst_box] at h_inst
  have h_box_ant : S.Prov (S.boxS (S.eval b k)
      (S.impS (S.boxS (S.eval a k) (S.inst p k)) (S.inst p k))) :=
    S.sigma1_box h_ant_le
  have h_box_c : S.Prov (S.boxS (S.eval c k) (S.inst p k)) :=
    S.prov_mp h_inst h_box_ant
  by_cases h_le : S.ProvLe (S.eval c k) (S.inst p k)
  · exact h_le
  · exfalso
    exact S.consistent (S.prov_mp (S.finite_check h_le) h_box_c)

/-- Theorem 2 (Inner-vs-outer impossibility barrier):
    For any admissible `(a, b, c)`, `Con_{a(k)} := Box_{a(k)} bot -> bot` has
    NO proof of length `<= b(k)` for all sufficiently large `k`, regardless of `c`. -/
theorem inner_outer_barrier {a b c : S.Budget} (h_adm : S.Admissible a b c) :
    ∃ K : Nat, ∀ k, K < k →
      ¬ S.ProvLe (S.eval b k) (S.impS (S.boxS (S.eval a k) S.botS) S.botS) := by
  rcases S.pointwise_soundness_from_consistency h_adm S.bot1 with ⟨K, hK⟩
  refine ⟨K, fun k hk h_con => ?_⟩
  have h_k := hK k hk
  rw [S.inst_bot] at h_k
  exact S.consistent (S.provLe_sound (h_k h_con))

/-- Corollary 2a (Friedman-Pudlak empty-admissible-`c` region):
    If `Con_n` has proofs of length `<= bound n` for all `n >= N0`, and
    `b(k) >= bound(a(k))` with `a(k) >= N0` occurs for arbitrarily large `k`,
    then NO budget `c` makes `(a, b, c)` admissible. -/
theorem friedman_pudlak_empty_c
    (bound : Nat → Nat) (N₀ : Nat)
    (h_fp : ∀ n, N₀ ≤ n → S.ProvLe (bound n) (S.impS (S.boxS n S.botS) S.botS))
    (a b : S.Budget)
    (h_io : ∀ K : Nat, ∃ k, K < k ∧ N₀ ≤ S.eval a k ∧ bound (S.eval a k) ≤ S.eval b k) :
    ∀ c : S.Budget, ¬ S.Admissible a b c := by
  intro c h_adm
  rcases S.inner_outer_barrier h_adm with ⟨K, hK⟩
  rcases h_io K with ⟨k, hk, hN, hle⟩
  exact hK k hk (S.provLe_mono hle (h_fp (S.eval a k) hN))

/-- Theorem 3 (Output-vs-outer impossibility barrier via the bounded Godel fixed point):
    For any fixed point `G_c` satisfying `G_c(k) <-> not Box_{c(k)} G_c(k)` in `S`,
    `G_c(k)` has no proof of length `<= c(k)`, and admissibility forces
    `Box_{a(k)} G_c(k) -> G_c(k)` to have no proof of length `<= b(k)` for all large `k`. -/
theorem output_outer_barrier
    {a b c : S.Budget} (h_adm : S.Admissible a b c)
    (G_c : S.Form1)
    (h_diag_fwd : ∀ k, S.Prov (S.impS (S.inst G_c k)
                                      (S.impS (S.boxS (S.eval c k) (S.inst G_c k)) S.botS))) :
    (∀ k, ¬ S.ProvLe (S.eval c k) (S.inst G_c k)) ∧
    (∃ K : Nat, ∀ k, K < k →
      ¬ S.ProvLe (S.eval b k) (S.impS (S.boxS (S.eval a k) (S.inst G_c k)) (S.inst G_c k))) := by
  have h_no_short : ∀ k, ¬ S.ProvLe (S.eval c k) (S.inst G_c k) := by
    intro k h_le
    have h_prov : S.Prov (S.inst G_c k) := S.provLe_sound h_le
    have h_box  : S.Prov (S.boxS (S.eval c k) (S.inst G_c k)) := S.sigma1_box h_le
    exact S.consistent (S.prov_mp (S.prov_mp (h_diag_fwd k) h_prov) h_box)
  refine ⟨h_no_short, ?_⟩
  rcases S.pointwise_soundness_from_consistency h_adm G_c with ⟨K, hK⟩
  exact ⟨K, fun k hk h_ant => h_no_short k (hK k hk h_ant)⟩

/-- Corollary 3a (Numeric outer-budget bound under a cheap-weakening hypothesis):
    If `G_c(k)` has an `S`-proof of length `<= M(k)` and weakening adds at most `toll(k)`
    (supplied here as the hypothesis `h_cheap` rather than derived from a concrete proof
    calculus), then `b(k) < M(k) + toll(k)` for all sufficiently large `k`. -/
theorem output_outer_numeric_bound
    {a b c : S.Budget} (h_adm : S.Admissible a b c)
    (G_c : S.Form1)
    (h_diag_fwd : ∀ k, S.Prov (S.impS (S.inst G_c k)
                                      (S.impS (S.boxS (S.eval c k) (S.inst G_c k)) S.botS)))
    (M toll : Nat → Nat)
    (h_cheap : ∀ k, S.ProvLe (M k) (S.inst G_c k) →
      S.ProvLe (M k + toll k) (S.impS (S.boxS (S.eval a k) (S.inst G_c k)) (S.inst G_c k)))
    (h_G_upper : ∀ k, S.ProvLe (M k) (S.inst G_c k)) :
    ∃ K : Nat, ∀ k, K < k → S.eval b k < M k + toll k := by
  rcases (S.output_outer_barrier h_adm G_c h_diag_fwd).2 with ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  by_cases h_lt : S.eval b k < M k + toll k
  · exact h_lt
  · exfalso
    have h_ge : M k + toll k ≤ S.eval b k := Nat.le_of_not_lt h_lt
    exact hK k hk (S.provLe_mono h_ge (h_cheap k (h_G_upper k)))

/-- Standalone `Nat` arithmetic lemma for Corollary 3b: if `k^d_b < C * k^(d_0 * d_c)`
    for all large `k`, then `d_b <= d_0 * d_c`. (Not formally linked in Lean to
    `output_outer_numeric_bound`; the bridge from `M(k) + toll(k) <= C * k^(d_0 * d_c)`
    is carried out in the note.) -/
theorem polynomial_degree_lower_bound
    (d_b d_c d_0 C K : Nat)
    (h_bound : ∀ k, K < k → k ^ d_b < C * k ^ (d_0 * d_c)) :
    d_b ≤ d_0 * d_c := by
  by_cases hle : d_b ≤ d_0 * d_c
  · exact hle
  · exfalso
    have hgt : d_0 * d_c + 1 ≤ d_b := Nat.succ_le_of_lt (Nat.lt_of_not_ge hle)
    let k := max (K + 1) (C + 1)
    have hk_gt : K < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self K) (Nat.le_max_left _ _)
    have hk_ge_C : C + 1 ≤ k := Nat.le_max_right _ _
    have hk_pos : 0 < k := Nat.lt_of_lt_of_le (Nat.succ_pos C) hk_ge_C
    have h_ineq := h_bound k hk_gt
    have h_pow_mono : k ^ (d_0 * d_c + 1) ≤ k ^ d_b :=
      Nat.pow_le_pow_right hk_pos hgt
    have h_pow_succ : k ^ (d_0 * d_c + 1) = k ^ (d_0 * d_c) * k := Nat.pow_succ k (d_0 * d_c)
    have h_C_lt : C < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self C) hk_ge_C
    have h_C_mul : C * k ^ (d_0 * d_c) ≤ k * k ^ (d_0 * d_c) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt h_C_lt)
    have h_rhs : k * k ^ (d_0 * d_c) = k ^ (d_0 * d_c + 1) := by
      rw [Nat.mul_comm, ← h_pow_succ]
    rw [h_rhs] at h_C_mul
    exact Nat.not_lt_of_ge (Nat.le_trans h_C_mul h_pow_mono) h_ineq

end BarrierSystem


/-! ## Part 3: Three-Coordinate Intensional Sensitivity (Theorem 4) -/

/-- Interface extending `BarrierSystem` with the PA induction rule and Godel's
    Second Incompleteness Theorem (`godel_second`), used for Theorem 4. -/
structure IntensionalSystem extends BarrierSystem where
  top1 : Form1
  shift1 : Budget → Budget
  -- PA induction on tails: if S |- p(K+1) and S |- ∀ k > K, p(k) -> p(k+1), then S |- ∀ k > K, p(k).
  shiftForm : Form1 → Form1
  shift_box_bot : ∀ (c : Budget),
    shiftForm (imp1 (box1 c bot1) bot1) = imp1 (box1 (shift1 c) bot1) bot1
  pa_tail_ind : ∀ {K : Nat} {p : Form1},
    Prov (inst p (K + 1)) →
    ProvForallGt K (imp1 p (shiftForm p)) →
    ProvForallGt K p
  -- Propositional contrapositive and syllogism inside ∀ k > K
  gt_mp : ∀ {K p q}, ProvForallGt K (imp1 p q) → ProvForallGt K p → ProvForallGt K q
  gt_syl : ∀ {K p q r},
    ProvForallGt K (imp1 p q) → ProvForallGt K (imp1 q r) → ProvForallGt K (imp1 p r)
  gt_contrapos : ∀ {K p q},
    ProvForallGt K (imp1 p q) → ProvForallGt K (imp1 (imp1 q bot1) (imp1 p bot1))
  gt_mono : ∀ {K₁ K₂ p}, K₁ ≤ K₂ → ProvForallGt K₁ p → ProvForallGt K₂ p
  -- Godel's Second Incompleteness Theorem: for any provably unbounded budget u,
  -- S cannot prove ∀ k > K, not Box_{u(k)} bot.
  UnboundedInS : Budget → Prop
  godel_second : ∀ (u : Budget) (K : Nat),
    UnboundedInS u → ¬ ProvForallGt K (imp1 (box1 u bot1) bot1)

namespace IntensionalSystem

variable (S : IntensionalSystem)

/-- Theorem 4(1) (Intensional sensitivity of the inner budget `a`):
    If `a'` satisfies the hypothesis `h_ant` that `Box_{b(k)}(Box_{a'(k)} bot -> bot)`
    is provable on a tail `K₀` (established in the note via quantifier distribution for
    the zero-fallback graph of MAIS-P2, which agrees with `a₀` at every standard `k`
    and is not constructed inside Lean), then `(a', b, c)` is inadmissible for EVERY `c`. -/
theorem intensional_sensitivity_inner
    (a' b c : S.Budget) (K₀ : Nat)
    (h_ant : S.ProvForallGt K₀ (S.box1 b (S.imp1 (S.box1 a' S.bot1) S.bot1))) :
    ¬ S.toBarrierSystem.Admissible a' b c := by
  intro h_adm
  rcases h_adm S.bot1 with ⟨K₁, hK₁⟩
  let K := max K₀ K₁
  have h_box_c : S.ProvForallGt K (S.box1 c S.bot1) :=
    S.gt_mp (S.gt_mono (Nat.le_max_right K₀ K₁) hK₁)
            (S.gt_mono (Nat.le_max_left K₀ K₁) h_ant)
  have h_inst := S.spec h_box_c (K + 1) (Nat.lt_succ_self K)
  rw [S.inst_box, S.inst_bot] at h_inst
  have h_no_bot : ¬ S.ProvLe (S.eval c (K + 1)) S.botS :=
    fun h => S.consistent (S.provLe_sound h)
  exact S.consistent (S.prov_mp (S.finite_check h_no_bot) h_inst)

/-- Theorem 4(2) (Intensional sensitivity of the outer budget `b`):
    Given a provably unbounded `c` and a budget `b'` satisfying `h_jump` (established in
    the note for the upward-jump graph agreeing with `b₀` on every standard `k`, which
    enters here as a hypothesis rather than being constructed in Lean), admissibility of
    `(a, b', c)` forces `S |- ∀ k > K, Con_{c(k)} -> Con_{c(k+1)}` and hence
    `S |- ∀ k > K, Con_{c(k)}` by PA induction, contradicting Godel's Second
    Incompleteness Theorem. -/
theorem intensional_sensitivity_outer
    (a b' c : S.Budget)
    (h_unb : S.UnboundedInS c)
    (h_jump : S.ProvForallGt 0
      (S.imp1 (S.box1 (S.shift1 c) S.bot1)
              (S.box1 b' (S.imp1 (S.box1 a S.bot1) S.bot1)))) :
    ¬ S.toBarrierSystem.Admissible a b' c := by
  intro h_adm
  rcases h_adm S.bot1 with ⟨K, hK⟩
  -- Inside S, for all k > K: Box_{c(k+1)} bot -> Box_{c(k)} bot
  have h_step_box : S.ProvForallGt K (S.imp1 (S.box1 (S.shift1 c) S.bot1) (S.box1 c S.bot1)) :=
    S.gt_syl (S.gt_mono (Nat.zero_le K) h_jump) hK
  -- Contrapositive: Con_{c(k)} -> Con_{c(k+1)}
  have h_step_con :
      S.ProvForallGt K
        (S.imp1 (S.imp1 (S.box1 c S.bot1) S.bot1)
                (S.imp1 (S.box1 (S.shift1 c) S.bot1) S.bot1)) :=
    S.gt_contrapos h_step_box
  -- Base case: S |- Con_{c(K+1)} by consistency + finite check
  have h_base : S.Prov (S.inst (S.imp1 (S.box1 c S.bot1) S.bot1) (K + 1)) := by
    rw [S.inst_imp, S.inst_box, S.inst_bot]
    have h_no : ¬ S.ProvLe (S.eval c (K + 1)) S.botS :=
      fun h => S.consistent (S.provLe_sound h)
    exact S.finite_check h_no
  -- PA induction yields S |- ∀ k > K, Con_{c(k)}, contradicting Godel's second theorem
  rw [← S.shift_box_bot c] at h_step_con
  have h_all_con : S.ProvForallGt K (S.imp1 (S.box1 c S.bot1) S.bot1) :=
    S.pa_tail_ind h_base h_step_con
  exact S.godel_second c K h_unb h_all_con

/-- Theorem 4(3) (Intensional sensitivity of the output budget `c`):
    Given a provably unbounded `u` and hypotheses `h_top_ant` and `h_c_guard`
    (established in the note for the zero-fallback output graph `c'` agreeing with `c₀`
    on every standard `k`, which enters here via hypotheses rather than being constructed
    in Lean), admissibility of `(a, b, c')` forces `S |- ∀ k > K, Con_{u(k)}`,
    contradicting Godel's Second Incompleteness Theorem. -/
theorem intensional_sensitivity_output
    (a b c' u : S.Budget) (K₀ : Nat)
    (h_unb : S.UnboundedInS u)
    (h_top_ant : S.ProvForallGt K₀ (S.box1 b (S.imp1 (S.box1 a S.top1) S.top1)))
    (h_c_guard : S.ProvForallGt 0
      (S.imp1 (S.box1 c' S.top1) (S.imp1 (S.box1 u S.bot1) S.bot1))) :
    ¬ S.toBarrierSystem.Admissible a b c' := by
  intro h_adm
  rcases h_adm S.top1 with ⟨K₁, hK₁⟩
  let K := max K₀ K₁
  have h_box_c' : S.ProvForallGt K (S.box1 c' S.top1) :=
    S.gt_mp (S.gt_mono (Nat.le_max_right K₀ K₁) hK₁)
            (S.gt_mono (Nat.le_max_left K₀ K₁) h_top_ant)
  have h_all_con : S.ProvForallGt K (S.imp1 (S.box1 u S.bot1) S.bot1) :=
    S.gt_mp (S.gt_mono (Nat.zero_le K) h_c_guard) h_box_c'
  exact S.godel_second u K h_unb h_all_con

end IntensionalSystem


/-! ## Part 4: Joint Consistency and Inhabitability Witnesses -/

/-- Well-founded GL Kripke model on `(Nat, <)` witnessing that `SufficientSystem`
    is jointly consistent and inhabited: `False` is not provable on any tail, and
    every axiom of `SufficientSystem` holds with zero `sorry`. Because `box1`
    discards its budget argument, this witnesses consistency and inhabitability
    rather than nontrivial proof-length dependence. -/
def kripkeDiag (p : Nat → Nat → Prop) (k : Nat) : Nat → Prop
  | w => (∀ m, m < w → kripkeDiag p k m) → p k w
termination_by w => w

theorem kripkeDiag_unfold (p : Nat → Nat → Prop) (k w : Nat) :
    kripkeDiag p k w ↔ ((∀ m, m < w → kripkeDiag p k m) → p k w) := by
  rw [kripkeDiag]

/-- Concrete consistent inhabitant of `SufficientSystem`. -/
def kripkeSufficientModel : SufficientSystem where
  Form1 := Nat → Nat → Prop
  Budget := Nat → Nat
  imp1 p q := fun k w => p k w → q k w
  box1 _ p := fun k w => ∀ w', w' < w → p k w'
  leForm u v := fun k _ => u k ≤ v k
  ProvForallGt K p := ∀ k, K < k → ∀ w, p k w
  lam k := k + 1
  constB A _ := A
  addB u v k := u k + v k
  compE g k := g k
  cS := 1
  gt_mono hle hp := fun k hk w => hp k (Nat.lt_of_le_of_lt hle hk) w
  gt_k _ _ _ := fun _ _ _ hp _ => hp
  gt_s _ _ _ _ := fun _ _ _ hpqr hpq hp => hpqr hp (hpq hp)
  gt_mp hpq hp := fun k hk w => hpq k hk w (hp k hk w)
  le_refl _ := fun _ _ _ => Nat.le_refl _
  le_trans h1 h2 := fun k hk w => Nat.le_trans (h1 k hk w) (h2 k hk w)
  le_add_left _ h := fun k hk w => Nat.add_le_add_left (h k hk w) _
  le_add_right _ h := fun k hk w => Nat.add_le_add_right (h k hk w) _
  le_add_assoc_rl _ _ _ := fun _ _ _ => Nat.le_of_eq (Nat.add_assoc _ _ _)
  le_add_assoc_lr _ _ _ := fun _ _ _ => Nat.le_of_eq (Nat.add_assoc _ _ _).symm
  le_add_comm _ _ := fun _ _ _ => Nat.le_of_eq (Nat.add_comm _ _)
  le_const_add _ _ := fun _ _ _ => Nat.le_refl _
  le_const_mono h := fun _ _ _ => h
  box_mono _ _ := fun _ _ _ h => h
  imp_dist _ _ _ _ := fun _ _ _ hpq hp w' hw' => hpq w' hw' (hp w' hw')
  inner_nec _ _ := fun _ _ _ hp _w' hw' w'' hw'' => hp w'' (Nat.lt_trans hw'' hw')
  tail_qd hp := ⟨0, fun k hk _ w' _ => hp k hk w'⟩
  param_diag _ p :=
    ⟨kripkeDiag p,
     fun k _ w h => (kripkeDiag_unfold p k w).mp h,
     fun k _ w h => (kripkeDiag_unfold p k w).mpr h⟩

/-- The Kripke witness is genuinely consistent: `False` is not provable on any tail. -/
theorem sufficient_system_consistent_model :
    ∀ K : Nat, ¬ kripkeSufficientModel.ProvForallGt K (fun _ _ => False) := by
  intro K h
  exact h (K + 1) (Nat.lt_succ_self K) 0

/-- Concrete consistent inhabitant of `BarrierSystem` (`Prov p := p`, `ProvLe _ p := p`),
    showing that all fields of `BarrierSystem` are jointly consistent and inhabited.
    Because `ProvLe` and `boxS`/`box1` discard the budget, theorems whose content is
    proof length are trivial here. -/
def truthBarrierModel : BarrierSystem where
  Sent := Prop
  Form1 := Nat → Prop
  Budget := Nat → Nat
  botS := False
  impS p q := p → q
  boxS _ p := p
  bot1 _ := False
  imp1 p q k := p k → q k
  box1 _ p k := p k
  inst p k := p k
  eval b k := b k
  Prov p := p
  ProvLe _ p := p
  ProvForallGt K p := ∀ k, K < k → p k
  consistent h := h
  provLe_sound h := h
  provLe_mono _ h := h
  prov_mp hpq hp := hpq hp
  spec hp k hk := hp k hk
  inst_bot _ := rfl
  inst_imp _ _ _ := rfl
  inst_box _ _ _ := rfl
  sigma1_box h := h
  finite_check h := h

/-- Witness confirming `truthBarrierModel` is consistent (`¬ truthBarrierModel.Prov
    truthBarrierModel.botS`, which reduces definitionally to `¬ False`). -/
theorem barrier_system_witness : ¬ truthBarrierModel.Prov truthBarrierModel.botS :=
  truthBarrierModel.consistent

/-! ### Consistent and inhabited model of `IntensionalSystem` (nonstandard `Nat ⊕ Int` cut) -/

/-- A predicate on `Nat ⊕ Int` (standard `Nat` plus a nonstandard `Int` block)
    that is eventually constant on `Nat`, agrees with that limit near `-infty`
    of `Int`, and is eventually constant near `+infty` of `Int`.
    Such predicates satisfy full tail PA induction while admitting a nonstandard
    contradiction proof at `z >= 0` in `Int`. -/
structure CoherentPred where
  val : Sum Nat Int → Prop
  std_const : ∃ N : Nat, ∀ k, N ≤ k → (val (Sum.inl k) ↔ val (Sum.inl N))
  glue_neg  : ∃ (N : Nat) (Z₁ : Int),
    (∀ k, N ≤ k → (val (Sum.inl k) ↔ val (Sum.inl N))) ∧
    (∀ z, z ≤ Z₁ → (val (Sum.inr z) ↔ val (Sum.inl N)))
  pos_const : ∃ Z₂ : Int, ∀ z, Z₂ ≤ z → (val (Sum.inr z) ↔ val (Sum.inr Z₂))

structure IntModelBudget where
  f : Nat → Nat
  unb : Bool
  thresh : Int

private def intModelBot : CoherentPred where
  val _ := False
  std_const := ⟨0, fun _ _ => Iff.rfl⟩
  glue_neg := ⟨0, 0, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  pos_const := ⟨0, fun _ _ => Iff.rfl⟩

private def intModelTop : CoherentPred where
  val _ := True
  std_const := ⟨0, fun _ _ => Iff.rfl⟩
  glue_neg := ⟨0, 0, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  pos_const := ⟨0, fun _ _ => Iff.rfl⟩

private def intModelImp (p q : CoherentPred) : CoherentPred where
  val x := p.val x → q.val x
  std_const := by
    rcases p.std_const with ⟨Np, hNp⟩
    rcases q.std_const with ⟨Nq, hNq⟩
    let N := max Np Nq
    refine ⟨N, fun k hk => ?_⟩
    have hp1 := hNp k (Nat.le_trans (Nat.le_max_left _ _) hk)
    have hp2 := hNp N (Nat.le_max_left _ _)
    have hq1 := hNq k (Nat.le_trans (Nat.le_max_right _ _) hk)
    have hq2 := hNq N (Nat.le_max_right _ _)
    exact ⟨fun h hpN => hq2.mpr (hq1.mp (h (hp1.mpr (hp2.mp hpN)))),
           fun h hpk => hq1.mpr (hq2.mp (h (hp2.mpr (hp1.mp hpk))))⟩
  glue_neg := by
    rcases p.glue_neg with ⟨Np, Zp, hNp, hZp⟩
    rcases q.glue_neg with ⟨Nq, Zq, hNq, hZq⟩
    let N := max Np Nq
    let Z₁ := min Zp Zq
    refine ⟨N, Z₁, ?_, ?_⟩
    · intro k hk
      have hp1 := hNp k (Nat.le_trans (Nat.le_max_left _ _) hk)
      have hp2 := hNp N (Nat.le_max_left _ _)
      have hq1 := hNq k (Nat.le_trans (Nat.le_max_right _ _) hk)
      have hq2 := hNq N (Nat.le_max_right _ _)
      exact ⟨fun h hpN => hq2.mpr (hq1.mp (h (hp1.mpr (hp2.mp hpN)))),
             fun h hpk => hq1.mpr (hq2.mp (h (hp2.mpr (hp1.mp hpk))))⟩
    · intro z hz
      have hp1 := hZp z (Int.le_trans hz (Int.min_le_left _ _))
      have hp2 := hNp N (Nat.le_max_left _ _)
      have hq1 := hZq z (Int.le_trans hz (Int.min_le_right _ _))
      have hq2 := hNq N (Nat.le_max_right _ _)
      exact ⟨fun h hpN => hq2.mpr (hq1.mp (h (hp1.mpr (hp2.mp hpN)))),
             fun h hpz => hq1.mpr (hq2.mp (h (hp2.mpr (hp1.mp hpz))))⟩
  pos_const := by
    rcases p.pos_const with ⟨Zp, hZp⟩
    rcases q.pos_const with ⟨Zq, hZq⟩
    let Z₂ := max Zp Zq
    refine ⟨Z₂, fun z hz => ?_⟩
    have hp1 := hZp z (Int.le_trans (Int.le_max_left _ _) hz)
    have hp2 := hZp Z₂ (Int.le_max_left _ _)
    have hq1 := hZq z (Int.le_trans (Int.le_max_right _ _) hz)
    have hq2 := hZq Z₂ (Int.le_max_right _ _)
    exact ⟨fun h hpZ => hq2.mpr (hq1.mp (h (hp1.mpr (hp2.mp hpZ)))),
           fun h hpz => hq1.mpr (hq2.mp (h (hp2.mpr (hp1.mp hpz))))⟩

private def intModelBox (b : IntModelBudget) (p : CoherentPred) : CoherentPred where
  val
    | Sum.inl k => p.val (Sum.inl k)
    | Sum.inr z => if b.unb = true ∧ b.thresh ≤ z then True else p.val (Sum.inr z)
  std_const := p.std_const
  glue_neg := by
    rcases p.glue_neg with ⟨N, Z₁, hN, hZ₁⟩
    refine ⟨N, min Z₁ (b.thresh - 1), hN, fun z hz => ?_⟩
    have hz1 : z ≤ Z₁ := Int.le_trans hz (Int.min_le_left _ _)
    have hzneg : ¬ (b.thresh ≤ z) := by
      have : z ≤ b.thresh - 1 := Int.le_trans hz (Int.min_le_right _ _)
      omega
    simp [hzneg, hZ₁ z hz1]
  pos_const := by
    rcases p.pos_const with ⟨Z₂, hZ₂⟩
    refine ⟨max Z₂ b.thresh, fun z hz => ?_⟩
    have hz_ge : b.thresh ≤ z := Int.le_trans (Int.le_max_right _ _) hz
    have hZ_ge : b.thresh ≤ max Z₂ b.thresh := Int.le_max_right _ _
    cases h_unb : b.unb
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
      have h1 := hZ₂ z (Int.le_trans (Int.le_max_left _ _) hz)
      have h2 := hZ₂ (max Z₂ b.thresh) (Int.le_max_left _ _)
      exact Iff.trans h1 h2.symm
    · simp [hz_ge, hZ_ge]

private def intModelShiftForm (p : CoherentPred) : CoherentPred where
  val
    | Sum.inl k => p.val (Sum.inl (k + 1))
    | Sum.inr z => p.val (Sum.inr (z + 1))
  std_const := by
    rcases p.std_const with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    have h1 := hN (k + 1) (Nat.le_trans hk (Nat.le_succ k))
    have h2 := hN (N + 1) (Nat.le_succ N)
    exact Iff.trans h1 h2.symm
  glue_neg := by
    rcases p.glue_neg with ⟨N, Z₁, hN, hZ₁⟩
    refine ⟨N, Z₁ - 1, ?_, ?_⟩
    · intro k hk
      have h1 := hN (k + 1) (Nat.le_trans hk (Nat.le_succ k))
      have h2 := hN (N + 1) (Nat.le_succ N)
      exact Iff.trans h1 h2.symm
    · intro z hz
      have hz' : z + 1 ≤ Z₁ := by omega
      have h1 := hZ₁ (z + 1) hz'
      have h2 := hN (N + 1) (Nat.le_succ N)
      exact Iff.trans h1 h2.symm
  pos_const := by
    rcases p.pos_const with ⟨Z₂, hZ₂⟩
    refine ⟨Z₂, fun z hz => ?_⟩
    have h1 := hZ₂ (z + 1) (by omega)
    have h2 := hZ₂ (Z₂ + 1) (by omega)
    exact Iff.trans h1 h2.symm

private theorem intModel_pa_tail_ind {K : Nat} {p : CoherentPred}
    (hbase : p.val (Sum.inl (K + 1)))
    (hstep : (∀ k, K < k → p.val (Sum.inl k) → p.val (Sum.inl (k + 1))) ∧
             (∀ z : Int, p.val (Sum.inr z) → p.val (Sum.inr (z + 1)))) :
    (∀ k, K < k → p.val (Sum.inl k)) ∧ (∀ z : Int, p.val (Sum.inr z)) := by
  have hstd : ∀ k, K < k → p.val (Sum.inl k) := by
    intro k hk
    have hdiff : ∀ d : Nat, p.val (Sum.inl (K + 1 + d)) := by
      intro d
      induction d with
      | zero => exact hbase
      | succ d ih =>
        have hgt : K < K + 1 + d := by omega
        exact hstep.1 (K + 1 + d) hgt ih
    have heq : k = K + 1 + (k - (K + 1)) := by omega
    rw [heq]
    exact hdiff (k - (K + 1))
  refine ⟨hstd, fun z => ?_⟩
  rcases p.glue_neg with ⟨N, Z₁, hN, hZ₁⟩
  have h_lim : p.val (Sum.inl N) :=
    (hN (max N (K + 1)) (Nat.le_max_left _ _)).mp
      (hstd (max N (K + 1)) (Nat.lt_of_lt_of_le (Nat.lt_succ_self K) (Nat.le_max_right _ _)))
  by_cases hz : z ≤ Z₁
  · exact (hZ₁ z hz).mpr h_lim
  · have h_shift : ∀ n : Nat, p.val (Sum.inr (Z₁ + (n : Int))) := by
      intro n
      induction n with
      | zero =>
        simpa using (hZ₁ Z₁ (Int.le_refl Z₁)).mpr h_lim
      | succ n ih =>
        have heq : Z₁ + ((n + 1 : Nat) : Int) = (Z₁ + (n : Int)) + 1 := by omega
        rw [heq]
        exact hstep.2 (Z₁ + (n : Int)) ih
    have h_nonneg : (0 : Int) ≤ z - Z₁ := by omega
    let n : Nat := Int.toNat (z - Z₁)
    have h_toNat : (n : Int) = z - Z₁ := Int.toNat_of_nonneg h_nonneg
    have h_eq : z = Z₁ + (n : Int) := by omega
    rw [h_eq]
    exact h_shift n

private theorem coherentPred_ext {p q : CoherentPred} (h : p.val = q.val) : p = q := by
  cases p
  cases q
  cases h
  rfl

/-- Concrete consistent nonstandard model of `IntensionalSystem` with a non-empty
    class of `UnboundedInS` budgets, proving that PA tail induction and Godel's
    second incompleteness theorem in `IntensionalSystem` are jointly consistent. -/
def nonstandardIntensionalModel : IntensionalSystem where
  Sent := Prop
  Form1 := CoherentPred
  Budget := IntModelBudget
  botS := False
  impS p q := p → q
  boxS _ p := p
  bot1 := intModelBot
  imp1 := intModelImp
  box1 := intModelBox
  inst p k := p.val (Sum.inl k)
  eval b k := b.f k
  Prov p := p
  ProvLe _ p := p
  ProvForallGt K p := (∀ k, K < k → p.val (Sum.inl k)) ∧ (∀ z : Int, p.val (Sum.inr z))
  consistent h := h
  provLe_sound h := h
  provLe_mono _ h := h
  prov_mp hpq hp := hpq hp
  spec hp k hk := hp.1 k hk
  inst_bot _ := rfl
  inst_imp _ _ _ := rfl
  inst_box _ _ _ := rfl
  sigma1_box h := h
  finite_check h := h
  top1 := intModelTop
  shift1 b := { f := fun k => b.f (k + 1), unb := b.unb, thresh := b.thresh - 1 }
  shiftForm := intModelShiftForm
  shift_box_bot c := by
    apply coherentPred_ext
    funext x
    cases x with
    | inl k => rfl
    | inr z =>
      dsimp [intModelShiftForm, intModelImp, intModelBox, intModelBot]
      have hiff : c.thresh ≤ z + 1 ↔ c.thresh - 1 ≤ z := by omega
      simp [hiff]
  pa_tail_ind hbase hstep := intModel_pa_tail_ind hbase hstep
  gt_mp hpq hp := ⟨fun k hk => hpq.1 k hk (hp.1 k hk), fun z => hpq.2 z (hp.2 z)⟩
  gt_syl h1 h2 := ⟨fun k hk hx => h2.1 k hk (h1.1 k hk hx), fun z hx => h2.2 z (h1.2 z hx)⟩
  gt_contrapos h := ⟨fun k hk hnb ha => hnb (h.1 k hk ha), fun z hnb ha => hnb (h.2 z ha)⟩
  gt_mono hle hp := ⟨fun k hk => hp.1 k (Nat.lt_of_le_of_lt hle hk), hp.2⟩
  UnboundedInS b := b.unb = true
  godel_second u _ h_unb h_con := by
    have h0 := h_con.2 u.thresh
    dsimp [intModelImp, intModelBox, intModelBot] at h0
    simp [h_unb] at h0

/-- Witness confirming `nonstandardIntensionalModel` is consistent AND has an
    unbounded budget satisfying `UnboundedInS`. -/
theorem intensional_system_consistent_model :
    (¬ nonstandardIntensionalModel.Prov nonstandardIntensionalModel.botS) ∧
    (∃ u : nonstandardIntensionalModel.Budget, nonstandardIntensionalModel.UnboundedInS u) :=
  ⟨nonstandardIntensionalModel.consistent, ⟨{ f := id, unb := true, thresh := 0 }, rfl⟩⟩

end MaisO18

-- Audit axioms of every main theorem (must be subset of [propext, Classical.choice, Quot.sound])
#print axioms MaisO18.SufficientSystem.internal_bounded_lob_sufficient
#print axioms MaisO18.SufficientSystem.internal_bounded_lob_simplified
#print axioms MaisO18.SufficientSystem.internal_bounded_lob_polynomial
#print axioms MaisO18.polynomial_budget_arithmetic
#print axioms MaisO18.polynomial_budget_linear_e
#print axioms MaisO18.tail_qd_from_unguarded
#print axioms MaisO18.BarrierSystem.pointwise_soundness_from_consistency
#print axioms MaisO18.BarrierSystem.inner_outer_barrier
#print axioms MaisO18.BarrierSystem.friedman_pudlak_empty_c
#print axioms MaisO18.BarrierSystem.output_outer_barrier
#print axioms MaisO18.BarrierSystem.output_outer_numeric_bound
#print axioms MaisO18.BarrierSystem.polynomial_degree_lower_bound
#print axioms MaisO18.IntensionalSystem.intensional_sensitivity_inner
#print axioms MaisO18.IntensionalSystem.intensional_sensitivity_outer
#print axioms MaisO18.IntensionalSystem.intensional_sensitivity_output
#print axioms MaisO18.sufficient_system_consistent_model
#print axioms MaisO18.barrier_system_witness
#print axioms MaisO18.intensional_system_consistent_model
