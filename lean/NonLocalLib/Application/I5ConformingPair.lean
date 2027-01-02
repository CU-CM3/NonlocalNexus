module

public import NonLocalLib.Application.I5EnergyPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I5 · joint Galerkin estimates including approximation of the lift

The test pair consists of differences of two discrete states with the same
prescribed trace, and of two discrete adjoints. This works with any conforming
trial graph, independently of continuity across cells. No inverse inequality or
mesh power is built into the estimate.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I5

open Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One upper bound for the bilinear form in mixed graph and energy norms. -/
theorem block_bound {β C : ℝ} (hβ : 0 < β) (hc : 0 ≤ C)
    (p q v z : F × H) (hv : ‖v.2‖ ≤ C * ‖v.1‖) (hz : ‖z.2‖ ≤ C * ‖z.1‖) :
    block β p q v z ≤ (β + 1 + C) * (size p + size q) * (‖v.1‖ + ‖z.1‖) := by
  have a := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm p.1 v.1)) hβ.le
  have b := ((le_abs_self _).trans (abs_real_inner_le_norm q.2 v.2)).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have d := (neg_le_abs ⟪p.2, z.2⟫).trans ((abs_real_inner_le_norm p.2 z.2).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
  have c := (le_abs_self _).trans (abs_real_inner_le_norm q.1 z.1)
  have e : β * ‖p.1‖ + C * ‖q.2‖ ≤ (β + 1 + C) * (size p + size q) := by
    unfold size
    ring_nf
    exact le_of_sub_nonneg (by ring_nf; positivity)
  have j : ‖q.1‖ + C * ‖p.2‖ ≤ (β + 1 + C) * (size p + size q) := by
    unfold size
    exact le_of_sub_nonneg (by ring_nf; positivity)
  unfold block
  linarith [mul_le_mul_of_nonneg_right e (norm_nonneg v.1),
    mul_le_mul_of_nonneg_right j (norm_nonneg z.1)]

/-- Constant for a sum of graph errors and the control error. -/
def factor (β C : ℝ) : ℝ := (1 + β⁻¹) * (1 + gain β C * (β + 1 + C))

-- claim: I5-result-2@2
/-- Section 5.1. Any conforming graph, continuous or discontinuous, gives
a joint quasi-optimal estimate against every pair with the discrete lift. -/
theorem coupled_cea {V W : Submodule ℝ (F × H)} (conforming : W ≤ V)
    {β C : ℝ} (hβ : 0 < β) (hc : 0 ≤ C) (obs : ∀ v ∈ V, ‖v.2‖ ≤ C * ‖v.1‖)
    {g d u w a b : F × H} {t f k : H}
    (exactSol : System V g t β u w f) (disc : System W d t β a b k)
    (p q : F × H) (hp : p - d ∈ W) (hq : q ∈ W) :
    size (u - a) + size (w - b) + ‖f - k‖ ≤
      factor β C * (size (u - p) + size (w - q)) := by
  let R := size (u - p) + size (w - q)
  have hr : 0 ≤ R := add_nonneg (size_nonneg _) (size_nonneg _)
  have h := defect_bound W hβ hc (r := (β + 1 + C) * R) (by positivity)
    (fun v hv => obs v (conforming hv)) disc hp hq (by
      intro v hv z hz
      rw [← exactSol.test _ _ (conforming hv) (conforming hz), ← block_sub]
      exact block_bound hβ hc _ _ _ _ (obs v (conforming hv)) (obs z (conforming hz)))
  have tri (u a p : F × H) : size (u - a) ≤ size (u - p) + size (a - p) := by
    have hh := pair_size_add (u - p) (p - a)
    rw [sub_add_sub_cancel] at hh
    have he : size (p - a) = size (a - p) := by
      simp only [size, Prod.fst_sub, Prod.snd_sub, norm_sub_rev p.1, norm_sub_rev p.2]
    rwa [he] at hh
  have e : size (u - a) + size (w - b) ≤ (1 + gain β C * (β + 1 + C)) * R := by
    dsimp [R] at h ⊢
    linarith only [tri u a p, tri w b q, h]
  have c : ‖w.2 - b.2‖ ≤ size (u - a) + size (w - b) := by
    simp only [size, Prod.fst_sub, Prod.snd_sub]
    linarith [norm_nonneg (u.1 - a.1), norm_nonneg (u.2 - a.2), norm_nonneg (w.1 - b.1)]
  rw [control_error hβ exactSol.2.2.1 disc.2.2.1, div_eq_inv_mul, factor]
  dsimp [R] at e
  linarith only [e, mul_le_mul_of_nonneg_left (c.trans e) (inv_nonneg.mpr hβ.le)]

#print axioms coupled_cea

end NonLocalLib.Application.I5
