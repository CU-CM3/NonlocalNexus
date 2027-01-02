module

public import NonLocalLib.Application.G1SmallSignal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Pair the two Gaussian tails before estimating the change of the threshold region. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1.Threshold
open ProbabilityTheory MeasureTheory Real Filter Topology Set
open scoped ENNReal NNReal Classical

variable {a u w x t m : ℝ} {D : ℝ → ℝ}

theorem exp_segment {v : ℝ} (h : 0 ≤ v) (hh : v ≤ 1) : exp v ≤ 1+2*v := by
  rcases le_total v (1/2) with hv|hv
  · rw [← neg_neg v,exp_neg,neg_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity : 0 ≤ 1+2*v))
    nlinarith
  have he : exp v * exp (1-v) ≤ 3 := by rw [← exp_add,add_sub_cancel]; exact exp_one_lt_three.le
  apply le_of_mul_le_mul_right _ (exp_pos (1-v))
  apply he.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity : 0 ≤ 1+2*v))
  nlinarith

theorem low_threshold (ht : 0 ≤ t) (hu : t ≤ 2) : exp (t^2/2) ≤ (t+1)^2 := by
  have he := exp_segment (show 0 ≤ t/2 by positivity) (by linarith)
  rw [show (1:ℝ)+2*(t/2) = t+1 by ring] at he
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le he 2)
  rw [sq (exp _),← exp_add]
  exact exp_le_exp.mpr (by nlinarith)

def moment (z : ℝ) := phi 0 z * z^2

def halfTail (a : ℝ) := ∫ x in Ioi a, moment x

theorem moment_int : Integrable moment := by
  unfold moment
  simpa using (variance 0).1

theorem moment_nn (z : ℝ) : 0 ≤ moment z := mul_nonneg (phi_pos _ _).le (sq_nonneg _)

theorem moment_le (z : ℝ) : moment z ≤ 1 := by
  have hb : (2:ℝ) ≤ √(2*π) := by
    apply Real.le_sqrt (by norm_num) (by positivity) |>.mpr
    linarith [Real.pi_gt_three]
  have hz : z^2 ≤ √(2*π) * exp (z^2/2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hb (exp_pos _).le)
    linarith [Real.add_one_le_exp (z^2/2)]
  simp only [moment,phi,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,
    neg_div,exp_neg,← mul_inv,inv_mul_le_iff₀ (by positivity : 0 < √(2*π) * exp (z^2/2))]
  simpa using hz

theorem moment_diff (ht : 0 ≤ t) (hx : 0 ≤ x) :
    moment (t-x) - moment (t+x) ≤ (2*t)*x := by
  have h : phi 0 (t-x) * exp (-(2*t*x)) = phi 0 (t+x) := by
    simp only [phi,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,mul_assoc,← exp_add]
    congr 2
    ring
  have h₁ : moment (t-x) * exp (-(2*t*x)) ≤ moment (t+x) := by
    unfold moment
    rw [mul_right_comm,h]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (phi_pos _ _).le
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2*t*x))) (moment_nn (t-x))
  have h₃ := mul_le_mul_of_nonneg_right (moment_le (t-x)) (by positivity : 0 ≤ 2*t*x)
  linarith

theorem reflection_tail (ht : 0 ≤ t) (hu : 0 ≤ u) :
    halfTail (t-u) + halfTail (t+u) ≤ 2*halfTail t + t*u^2 := by
  have h₁ : IntervalIntegrable (fun x => moment (t-x)) volume 0 u :=
    (moment_int.comp_sub_left t).intervalIntegrable
  have h₂ : IntervalIntegrable (fun x => moment (t+x)) volume 0 u :=
    (moment_int.comp_add_left t).intervalIntegrable
  have h₃ : IntervalIntegrable (fun x : ℝ => 2*t*x) volume 0 u :=
    (by fun_prop : Continuous (fun x : ℝ => 2*t*x)).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hu (h₁.sub h₂) h₃
    (fun x hx => moment_diff ht hx.1)
  change (∫ x in (0:ℝ)..u, moment (t-x) - moment (t+x)) ≤ ∫ x in (0:ℝ)..u, 2*t*x at h
  rw [intervalIntegral.integral_sub h₁ h₂,
    intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_comp_add_left,
    sub_zero,add_zero,intervalIntegral.integral_const_mul,integral_id] at h
  have h₄ (a b : ℝ) : (∫ x in a..b, moment x) + halfTail b = halfTail a :=
    intervalIntegral.integral_interval_add_Ioi moment_int.integrableOn moment_int.integrableOn
  linarith [h₄ (t-u) t,h₄ t (t+u)]

def region (a : ℝ) := (Ici a).indicator moment

def twoTails (t u x : ℝ) := region (t-u) (x-u) + region (t+u) (u-x)

theorem region_nn (a x : ℝ) : 0 ≤ region a x :=
  indicator_nonneg (fun y _ => moment_nn y) x

theorem two_integral (t u : ℝ) : Integrable (twoTails t u) ∧
    (∫ x, twoTails t u x) = halfTail (t-u) + halfTail (t+u) := by
  have hi (a : ℝ) : Integrable (region a) := moment_int.indicator measurableSet_Ici
  have he (a : ℝ) : (∫ x, region a x) = halfTail a := by
    rw [region,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,halfTail]
  have hr := (hi (t-u)).comp_sub_right u
  have hl := (hi (t+u)).comp_sub_left u
  refine ⟨hr.add hl,?_⟩
  unfold twoTails
  rw [integral_add hr hl,integral_sub_right_eq_self,integral_sub_left_eq_self,he,he]

theorem moment_neg (x : ℝ) : moment (-x) = moment x := by rw [moment,phi_even,neg_sq,moment]

theorem two_equal (ht : 0 < t) : twoTails t 0 = loss (cutoff false t) 0 := by
  funext x
  simp only [twoTails,sub_zero,add_zero,zero_sub,region,indicator,mem_Ici,moment_neg,
    loss,cutoff,Bool.false_eq_true,ite_false]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,ite_eq_right (by linarith : ¬ t ≤ -x)]
    split_ifs <;> simp [moment]
  rw [abs_of_nonpos h,ite_eq_right (by linarith : ¬ t ≤ x)]
  split_ifs <;> simp [moment]

theorem two_majorize (soft : Bool) (ht : 0 ≤ t) (u x : ℝ) :
    loss (cutoff soft t) u x ≤ u^2 * phi u x + twoTails t u x := by
  have h₁ := region_nn (t-u) (x-u)
  have h₂ := region_nn (t+u) (u-x)
  by_cases hx : t ≤ |x|
  · apply (mul_le_mul_of_nonneg_left (between soft ht x u) (phi_pos u x).le).trans
    rw [mul_add,mul_comm _ (u^2)]
    apply add_le_add le_rfl
    rw [shift_zero]
    change moment (x-u) ≤ _
    unfold twoTails
    rcases le_abs.mp hx with h|h
    · apply le_add_of_le_of_nonneg _ h₂
      rw [region,indicator_of_mem (show x-u ∈ Ici (t-u) by rw [mem_Ici]; linarith)]
    apply le_add_of_nonneg_of_le h₁
    rw [region,indicator_of_mem (show u-x ∈ Ici (t+u) by rw [mem_Ici]; linarith),
      show u-x = -(x-u) by ring,moment_neg]
  have h : cutoff soft t x = 0 := by simp [cutoff,hx]
  rw [loss,h,zero_sub,neg_sq,mul_comm _ (u^2)]
  exact le_add_of_nonneg_right (add_nonneg h₁ h₂)

#print axioms reflection_tail
#print axioms two_equal
#print axioms two_majorize

end NonLocalLib.Application.G1.Threshold
