module

public import NonLocalLib.Application.I5PairApproximation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I5 · where the finite element exponents enter

The dual approximation is required uniformly for all three unit loads.
The resulting power estimate is conditional on explicit approximation
hypotheses. It does not establish those hypotheses on a particular mesh.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I5

open Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem right_sub (β : ℝ) (u w v z p q : F × H) :
    block β u w (v - p) (z - q) = block β u w v z - block β u w p q := by
  simp only [block, Prod.fst_sub, Prod.snd_sub, inner_sub_right]
  ring

theorem norming {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (x : Y) :
    ∃ y : Y, ‖y‖ ≤ 1 ∧ ⟪x, y⟫ = ‖x‖ := by
  by_cases h : x = 0
  · exact ⟨0, by simp, by simp [h]⟩
  have hn := norm_ne_zero_iff.mpr h
  refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
  · simp [norm_smul, hn]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Approximate every dual solution for the two measurements and the
observation of the adjoint, with error in the energy coordinates. -/
def DualApprox (V W : Submodule ℝ (F × H)) (β : ℝ) (R : F × H →ₗ[ℝ] Y) (η : ℝ) : Prop :=
  ∀ y z : Y, ∀ l : H, ‖y‖ ≤ 1 → ‖z‖ ≤ 1 → ‖l‖ ≤ 1 →
    ∃ v ∈ V, ∃ j ∈ V,
      (∀ x ∈ V, ∀ e ∈ V, block β x e v j = ⟪R x, y⟫ + ⟪R e, z⟫ + ⟪e.2, l⟫) ∧
      ∃ i ∈ W, ∃ k ∈ W, ‖(v - i).1‖ + ‖(j - k).1‖ ≤ η

theorem dual_gain {V W : Submodule ℝ (F × H)} (conforming : W ≤ V)
    {β C η : ℝ} (hβ : 0 < β) (hc : 0 ≤ C) (obs : ∀ v ∈ V, ‖v.2‖ ≤ C * ‖v.1‖)
    {R : F × H →ₗ[ℝ] Y} (dual : DualApprox V W β R η)
    {x e : F × H} (hx : x ∈ V) (he : e ∈ V)
    (ortho : ∀ i ∈ W, ∀ k ∈ W, block β x e i k = 0) :
    ‖R x‖ + ‖R e‖ + ‖e.2‖ ≤ (β + 1 + C) * (size x + size e) * η := by
  obtain ⟨y, hy, ey⟩ := norming (R x)
  obtain ⟨z, hz, ez⟩ := norming (R e)
  obtain ⟨l, hl, el⟩ := norming e.2
  obtain ⟨v, hv, j, hj, eq, i, hi, k, hk, a⟩ := dual y z l hy hz hl
  have b := block_bound hβ hc x e (v - i) (j - k)
    (obs _ (V.sub_mem hv (conforming hi))) (obs _ (V.sub_mem hj (conforming hk)))
  rw [right_sub, ortho i hi k hk, sub_zero, eq x hx e he, ey, ez, el] at b
  exact b.trans (mul_le_mul_of_nonneg_left a
    (mul_nonneg (by positivity) (add_nonneg (size_nonneg _) (size_nonneg _))))

-- claim: I5-result-2@2
/-- A joint estimate for arbitrary conforming spaces, with a conditional
dual rate for the homogeneous problems in (5.10a,b). Here the measurement
R is linear on graph coordinates. The rate requires two approximation
estimates, including one for the transposed coupled system. -/
theorem paired_estimates {V W : Submodule ℝ (F × H)} (conforming : W ≤ V)
    {β C : ℝ} (hβ : 0 < β) (hc : 0 ≤ C) (obs : ∀ v ∈ V, ‖v.2‖ ≤ C * ‖v.1‖)
    {g d u w a b : F × H} {t f k : H}
    (sol : System V g t β u w f) (disc : System W d t β a b k)
    (p q : F × H) (hp : p - d ∈ W) (hq : q ∈ W)
    (R : F × H →ₗ[ℝ] Y) :
    size (u - a) + size (w - b) + ‖f - k‖ ≤ factor β C * (size (u - p) + size (w - q)) ∧
    ∀ h m s r τ P D : ℝ, 0 < h → 0 ≤ D → g = 0 → d = 0 →
      size (u - p) + size (w - q) ≤ P * h ^ (m + τ - s) →
      DualApprox V W β R (D * h ^ (s - r)) →
      ‖R (u - a)‖ + ‖R (w - b)‖ + β * ‖f - k‖ ≤
        (β + 1 + C) * factor β C * P * D * h ^ (m + τ - r) := by
  have main := coupled_cea conforming hβ hc obs sol disc p q hp hq
  refine ⟨main, ?_⟩
  intro h m s r τ P D hh hd hg h0 primal dual
  have hu : u ∈ V := by simpa only [hg, sub_zero] using sol.1.1
  have ha : a ∈ W := by simpa only [h0, sub_zero] using disc.1.1
  have e := dual_gain conforming hβ hc obs dual (V.sub_mem hu (conforming ha))
    (V.sub_mem sol.2.1 (conforming disc.2.1)) (by
      intro i hi j hj
      rw [block_sub, sol.test _ _ (conforming hi) (conforming hj), disc.test _ _ hi hj, sub_self])
  have gain0 : 0 ≤ factor β C := by
    have m0 := lt_min hβ one_pos
    unfold factor gain
    positivity
  have bnd : size (u - a) + size (w - b) ≤ factor β C * (P * h ^ (m + τ - s)) :=
    (le_add_of_nonneg_right (norm_nonneg (f - k))).trans
      (main.trans (mul_le_mul_of_nonneg_left primal gain0))
  rw [control_error hβ sol.2.2.1 disc.2.2.1, mul_div_cancel₀ _ hβ.ne']
  apply e.trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bnd (show 0 ≤ β + 1 + C by positivity))
    (show 0 ≤ D * h ^ (s - r) by positivity)).trans
  rw [show m + τ - r = (m + τ - s) + (s - r) by ring, Real.rpow_add hh]
  exact le_of_eq (by ring)

#print axioms paired_estimates

end NonLocalLib.Application.I5
