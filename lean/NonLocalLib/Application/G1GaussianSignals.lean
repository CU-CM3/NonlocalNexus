module

public import NonLocalLib.Application.G1GaussianRisk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Two signals force a logarithmic diagonal lower bound. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1.Threshold
open ProbabilityTheory MeasureTheory Real Filter Topology Set
open scoped ENNReal NNReal Classical

variable {a u w x t m : ℝ} {D : ℝ → ℝ}

def amplitude (t : ℝ) := t-2*√t

theorem exp_dom (ht : 4 ≤ t) (ha : a = amplitude t) (hx : (x-a)^2 ≤ t) :
    phi a x * t ≤ (exp (t^2/2)/t) * phi 0 x := by
  have ht' : 0 < t := by linarith
  have hs := Real.sq_sqrt ht'.le
  have hr := Real.sqrt_nonneg t
  have hp : 2 ≤ √t := by nlinarith
  have hn : 0 ≤ a := by rw [ha,amplitude]; nlinarith
  have hx' : x-a ≤ √t := by nlinarith
  have h₁ : -(x-a)^2/2 + (t+t) ≤ t^2/2 + -(x^2)/2 := by
    have h := mul_le_mul_of_nonneg_left hx' hn
    rw [ha,amplitude] at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left hp ht'.le]
  have h₂ : t ≤ exp t := by linarith [Real.add_one_le_exp t]
  have he := Real.exp_le_exp.mpr h₁
  rw [exp_add,exp_add,exp_add] at he
  have hb := mul_le_mul h₂ h₂ ht'.le (Real.exp_pos t).le
  have hc := (mul_le_mul_of_nonneg_left hb (Real.exp_pos (-(x-a)^2/2)).le).trans he
  simp only [phi,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  rw [div_mul_eq_mul_div,le_div_iff₀ ht']
  convert mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (√(2*π))⁻¹) using 1 <;> ring

theorem loss_pair (ht : 4 ≤ t) (ha : a = amplitude t) (D : ℝ → ℝ) (x : ℝ) :
    (1-1/t)*a^2 * (phi a x - (phi a x * (x-a)^2)/t) ≤
    loss D a x + (exp (t^2/2)/t) * loss D 0 x := by
  have ht' : 0 < t := by linarith
  have hn : 0 ≤ 1-1/t := sub_nonneg.mpr ((div_le_one ht').mpr (by linarith))
  have hp := phi_pos a x
  by_cases hx : (x-a)^2 ≤ t
  · have hk := exp_dom ht ha hx
    have h₁ : (1-1/t)*a^2 ≤ (D x-a)^2 + t * D x^2 := by
      field_simp
      nlinarith [sq_nonneg (a-t*D x),mul_nonneg ht'.le (sq_nonneg (D x))]
    have h₂ := mul_le_mul_of_nonneg_left h₁ hp.le
    have h₃ := mul_le_mul_of_nonneg_right hk (sq_nonneg (D x))
    apply (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity :
      0 ≤ phi a x * (x-a)^2/t)) (mul_nonneg hn (sq_nonneg a))).trans
    unfold loss
    rw [sub_zero]
    linarith
  have hh : phi a x - (phi a x * (x-a)^2)/t ≤ 0 := by
    rw [sub_nonpos,le_div_iff₀ ht']
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hx) hp.le
  exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hn (sq_nonneg _)) hh).trans
    (add_nonneg (loss_nn ..) (mul_nonneg (by positivity) (loss_nn ..)))

-- claim: G1-t3-6@2
/-- The Gaussian density at a positive signal is dominated on a typical
interval by the density at zero times the stated likelihood budget. -/
theorem two_signal (ht : 4 ≤ t) (ha : a = amplitude t) (hd : Admissible D) :
    (1-1/t)^2*a^2 ≤ risk D a + (exp (t^2/2)/t)*risk D 0 := by
  have hi := (phi_int a).sub ((variance a).1.div_const t)
  have hf := hi.const_mul ((1-1/t)*a^2)
  have hg := (hd.2 0).const_mul (exp (t^2/2)/t)
  have h := integral_mono hf ((hd.2 a).add hg) (loss_pair ht ha D)
  simp only [Pi.sub_apply,Pi.add_apply] at h
  rw [integral_const_mul,integral_sub (phi_int a) ((variance a).1.div_const t),
    integral_div,phi_total,(variance a).2,integral_add (hd.2 a) hg,integral_const_mul] at h
  unfold risk
  exact le_trans (le_of_eq (by ring)) h

#print axioms two_signal

end NonLocalLib.Application.G1.Threshold
