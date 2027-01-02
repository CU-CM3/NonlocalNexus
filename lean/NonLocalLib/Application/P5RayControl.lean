module

public import NonLocalLib.Application.P5RayAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · An integral bound for longitudinal differences

A single positive value of the unscaled kernel controls a smaller
ball. The extra two powers of the radius come from using the actual
chord vector in the scalar product.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5.Directional

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open JumpSpace Probe BondHistory RadialMoment BoundedAverage
variable {d : ℕ} {Ω U : Set (V d)} {ρ g : ℝ → ℝ} {δ D R a c : ℝ}
    {f : V d → V d} {w : V d → ℝ}

theorem ray_eq (f : V d → V d) (z : V d) :
    ray f z = ‖z‖^2 * chord f z := by
  rw [ray,jump,chord,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [inc,← mul_pow,← real_inner_smul_right,axis_cancel]

theorem ray_meas (hm : Measurable f) : Measurable (ray f) := by
  have h : Measurable (fun p : V d × V d => inc f p.1 p.1 p.2 ^ 2) :=
    (((hm.comp (measurable_snd.add measurable_fst)).sub (hm.comp measurable_snd)).inner
      measurable_fst).pow_const 2
  exact (StronglyMeasurable.integral_prod_right h.stronglyMeasurable).measurable

/-- R is one quarter of an inner positive radius. -/
def radius (a δ : ℝ) := a * δ / 4
def factor (d : ℕ) (a c : ℝ) := 9 * (4/a)^(d+2) / c

theorem ray_weight (hg : Density d g) (hs : Shape g) (ha : a ∈ Ioo (0:ℝ) 1)
    (hc : c = g a / a^2) (hp : 0 < c) (hδ : 0 < δ) (z : V d) :
    budgetRay f (radius a δ) z ≤
      (factor d a c * (radius a δ)^(d+4)) * (shortProfile d g δ z * chord f z) := by
  have ha₀ := ha.1
  have hi : 0 ≤ shortProfile d g δ z := by
    rw [shortProfile,short]
    split
    · exact div_nonneg (div_nonneg (hg.pos _ (by positivity)) (by positivity)) (sq_nonneg _)
    exact le_rfl
  have hn : 0 ≤ (factor d a c * (radius a δ)^(d+4)) * (shortProfile d g δ z * chord f z) :=
    mul_nonneg (by unfold factor radius; positivity) (mul_nonneg hi (chord_nonneg _ _))
  unfold budgetRay
  by_cases h : z ∈ ball (0 : V d) (3*radius a δ)
  · rw [indicator_of_mem h,ray_eq]
    rw [mem_ball,dist_zero_right] at h
    by_cases hz : z = 0
    · rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
      exact hz ▸ hn
    have h₁ := norm_pos_iff.mpr hz
    have h₂ : ‖z‖ < a*δ := by unfold radius at h; nlinarith
    have h₃ : ‖z‖ < δ := by nlinarith [mul_lt_mul_of_pos_right ha.2 hδ]
    have h₄ : c ≤ g (‖z‖/δ)/(‖z‖/δ)^2 := hc.le.trans
      (hs ⟨div_pos h₁ hδ,(div_lt_one hδ).mpr h₃⟩ ha ((div_lt_iff₀ hδ).mpr h₂).le)
    rw [shortProfile,short,ite_eq_left h₃,profile,leading_scaled d g h₁ hδ,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (chord_nonneg _ _)
    calc
      _ ≤ (3 * radius a δ)^2 := pow_le_pow_left₀ h₁.le h.le 2
      _ = factor d a c * (radius a δ)^(d+4) * (c/δ^(d+2)) := by
        unfold factor radius
        simp only [pow_add,div_pow,mul_pow]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₄ (by positivity))
          (by unfold factor radius; positivity)
  rwa [indicator_of_notMem h]

theorem ray_control (hg : Density d g) (hs : Shape g) (ha : a ∈ Ioo (0:ℝ) 1)
    (hc : c = g a / a^2) (hp : 0 < c) (hδ : 0 < δ) (hm : Measurable f)
    {L : ℝ} (hi : Integrable (shifted (shortProfile d g δ) f) (volume.prod volume))
    (hl : (∫ p, shifted (shortProfile d g δ) f p ∂volume.prod volume) ≤ L) :
    Integrable (budgetRay f (radius a δ)) ∧
    (∫ z, budgetRay f (radius a δ) z) ≤ factor d a c * (radius a δ)^(d+4) * L := by
  have ha₀ := ha.1
  have hk := hi.integral_prod_left
  rw [integral_prod _ hi] at hl
  simp_rw [integral_chord] at hk hl
  have h := hk.const_mul (factor d a c * (radius a δ)^(d+4))
  have hu : Integrable (budgetRay f (radius a δ)) := by
    refine h.mono' ((ray_meas hm).indicator measurableSet_ball).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ budgetRay f (radius a δ) z from
      indicator_nonneg (fun _ _ => jump_nn _ _ _) _)]
    exact ray_weight hg hs ha hc hp hδ z
  refine ⟨hu,(integral_mono hu h (ray_weight hg hs ha hc hp hδ)).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hl (by unfold factor radius; positivity)

#print axioms ray_control

end NonLocalLib.Application.P5.Directional
