module

public import NonLocalLib.Application.G1GaussianReflection
public import NonLocalLib.Application.G1GaussianLevels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! The risk cap and the small-signal allowance. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1.Threshold
open ProbabilityTheory MeasureTheory Real Filter Topology Set
open scoped ENNReal NNReal Classical

variable {a u w x t m : ℝ} {D : ℝ → ℝ}

theorem integrate_square {b c : ℝ}
    (hd : Admissible D)
    (h : ∀ x, (D x-u)^2 + (D (2*u-x)-u)^2 ≤ 2*b + 2*c*(x-u)^2) :
    risk D u ≤ b+c := by
  have hi := hd.2 u
  have hj := hi.comp_sub_left (2*u)
  have hf := (phi_int u).const_mul (2*b)
  have hg := (variance u).1.const_mul (2*c)
  have h₀ : ∀ x, loss D u x + loss D u (2*u-x) ≤
      2*b * phi u x + 2*c*(phi u x*(x-u)^2) := by
    intro x
    have he : phi u (2*u-x) = phi u x := by
      rw [shift_zero,show 2*u-x-u=-(x-u) by ring,phi_even,← shift_zero]
    rw [loss,loss,he,← mul_add]
    exact (mul_le_mul_of_nonneg_left (h x) (phi_pos u x).le).trans_eq (by ring)
  have hh := integral_mono (hi.add hj) (hf.add hg) h₀
  simp only [Pi.add_apply] at hh
  rw [integral_add hi hj,integral_sub_left_eq_self,integral_add hf hg,
    integral_const_mul,integral_const_mul,phi_total,(variance u).2] at hh
  unfold risk
  linarith

theorem crude (soft : Bool) (ht : 0 ≤ t) (u : ℝ) :
    risk (cutoff soft t) u ≤ u^2+1 := by
  apply integrate_square (b:=u^2) (c:=1) (broad_risk soft ht).1
  intro x
  linarith [between soft ht x u,between soft ht (2*u-x) u]

theorem zero_tail (ht : √2 ≤ t) : 2*halfTail t ≤ t^2 / exp (t^2/2) := by
  have hp : 0 < t := lt_of_lt_of_le (by positivity : (0:ℝ) < √2) ht
  have he := (two_integral t 0).2
  rw [two_equal hp,sub_zero,add_zero,← two_mul] at he
  have hs := small_risk false hp.le (u:=0) (by simpa using ht) (w:=t) (by simp)
  rw [← he,div_eq_mul_inv,← Real.exp_neg,← neg_div]
  simpa [risk] using hs

theorem signal_cap (soft : Bool) (ht : 0 ≤ t) (u : ℝ) :
    risk (cutoff soft t) u ≤ t^2+1 + (t^2+1)/exp (t^2/2) := by
  have he : 0 ≤ (t^2+1)/exp (t^2/2) := by positivity
  have hd := (broad_risk soft ht).1
  cases soft
  · rcases le_or_gt |u| t with h|h
    · apply (crude false ht u).trans
      have hb := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hb
      linarith
    have h₁ : risk (cutoff false t) u ≤ (t^2+t)/2 + (2+t)/2 := by
      apply integrate_square hd
      intro x
      exact (hard_pair ht h x).trans_eq (by ring)
    rcases le_total 2 t with hh|hh
    · nlinarith
    have hh' : 1/2 ≤ (t^2+1)/exp (t^2/2) := by
      rw [le_div_iff₀ (exp_pos _)]
      nlinarith [low_threshold ht hh,sq_nonneg (t-1)]
    nlinarith [sq_nonneg (t-1)]
  apply le_trans _ (le_add_of_nonneg_right he)
  apply integrate_square hd
  intro x
  simpa using soft_pair ht x u

theorem signal_allowance (soft : Bool) (ht : 0 ≤ t) (u : ℝ) :
    risk (cutoff soft t) u ≤ (t^2+1)/exp (t^2/2) + (t^2+1)*u^2 := by
  rcases le_total t (√2) with hs|hs
  · have hh : exp (t^2/2) ≤ t^2+1 := by
      have hb := pow_le_pow_left₀ ht hs 2
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hb
      linarith [exp_segment (by positivity : 0 ≤ t^2/2) (by linarith)]
    nlinarith [crude soft ht u,(one_le_div (exp_pos _)).mpr hh,sq_nonneg (t*u)]
  have h₀ : 1 ≤ t := by
    have h : (1:ℝ) ≤ √2 := by norm_num [Real.le_sqrt]
    exact h.trans hs
  have h : halfTail (t-u) + halfTail (t+u) ≤ 2*halfTail t + t*u^2 := by
    rcases le_total 0 u with hx|hx
    · exact reflection_tail ht hx
    have h := reflection_tail ht (neg_nonneg.mpr hx)
    rw [sub_neg_eq_add,← sub_eq_add_neg,neg_sq,add_comm (halfTail _)] at h
    exact h
  obtain ⟨hi,he⟩ := two_integral t u
  have hr := (phi_int u).const_mul (u^2)
  have hf := integral_mono ((broad_risk soft ht).1.2 u) (hr.add hi) (two_majorize soft ht u)
  simp only [Pi.add_apply] at hf
  rw [integral_add hr hi,integral_const_mul,phi_total,he] at hf
  have hb := div_le_div_of_nonneg_right (by linarith : t^2 ≤ t^2+1) (exp_pos (t^2/2)).le
  unfold risk
  nlinarith [zero_tail hs,mul_nonneg (by nlinarith : 0 ≤ t^2-t) (sq_nonneg u)]

#print axioms signal_cap
#print axioms signal_allowance

end NonLocalLib.Application.G1.Threshold
