module

public import NonLocalLib.Application.G1GaussianTails
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Small-signal risk without conditioning on a simultaneous noise event. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1.Threshold
open ProbabilityTheory MeasureTheory Real Filter Topology Set
open scoped ENNReal NNReal Classical

variable {a u w x t m : ℝ} {D : ℝ → ℝ}

theorem between (soft : Bool) (ht : 0 ≤ t) (x u : ℝ) :
    (cutoff soft t x-u)^2 ≤ u^2+(x-u)^2 := by
  have ha : |cutoff soft t x-u| ≤ max |u| |x-u| := by
    have h₁ := abs_le.mp (le_max_left |u| |x-u|)
    have h₂ := abs_le.mp (le_max_right |u| |x-u|)
    rw [abs_le]
    unfold cutoff
    split_ifs <;> grind [abs_of_nonneg,abs_of_neg]
  have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at h
  rcases le_total |u| |x-u| with he|he
  · rw [max_eq_right he,sq_abs] at h
    linarith [sq_nonneg u]
  rw [max_eq_left he,sq_abs] at h
  linarith [sq_nonneg (x-u)]

theorem small_point (soft : Bool) (ht : 0 ≤ t) (hu : √2 ≤ t-|u|) (hw : w = t-|u|)
    (x : ℝ) (he : x ≠ u-w) :
    loss (cutoff soft t) u x ≤ u^2*phi u x + (w^2*exp (-(w^2)/2)) * envelope u w x := by
  have ht' : 0 ≤ t := ht
  by_cases hx : t ≤ |x|
  · have hh : w ≤ |x-u| := by linarith [abs_sub_abs_le_abs_sub x u]
    have hb := tails (by linarith : √2 ≤ w) hh he
    apply (mul_le_mul_of_nonneg_left (between soft ht' x u) (phi_pos u x).le).trans
    rw [mul_add,mul_comm _ (u^2)]
    exact add_le_add le_rfl hb
  have h : cutoff soft t x = 0 := by simp [cutoff,hx]
  rw [loss,h,zero_sub,neg_sq,mul_comm _ (u^2)]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (envelope_nn ..))

theorem small_risk (soft : Bool) (ht : 0 ≤ t) (hu : √2 ≤ t-|u|) (hw : w = t-|u|) :
    risk (cutoff soft t) u ≤ u^2 + w^2*exp (-(w^2)/2) := by
  have hi := (broad_risk soft ht).1.2 u
  obtain ⟨hh,he⟩ := envelope_total u w
  have h₁ := (phi_int u).const_mul (u^2)
  have h₂ := hh.const_mul (w^2*exp (-(w^2)/2))
  apply (integral_mono_ae hi (h₁.add h₂) ?_).trans_eq
  · simp only [Pi.add_apply]
    rw [integral_add h₁ h₂,integral_const_mul,phi_total,integral_const_mul,he,mul_one,mul_one]
  have h₃ : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ u-w := by simp [ae_iff]
  filter_upwards [h₃] with x hx
  exact small_point soft ht hu hw x hx

#print axioms small_risk

end NonLocalLib.Application.G1.Threshold
