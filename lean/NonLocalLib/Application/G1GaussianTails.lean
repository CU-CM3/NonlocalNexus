module

public import NonLocalLib.Application.G1GaussianRisk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! An exact-width comparison for the two Gaussian tails. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1.Threshold
open ProbabilityTheory MeasureTheory Real Filter Topology Set
open scoped ENNReal NNReal Classical

variable {a u w x t m : ℝ} {D : ℝ → ℝ}

def upper := (Ici (0:ℝ)).indicator (phi 0)
def lower := (Ici (0:ℝ))ᶜ.indicator (phi 0)

def envelope (u w x : ℝ) := upper (x-(u+w)) + lower (x-(u-w))

theorem envelope_nn (u w x : ℝ) : 0 ≤ envelope u w x :=
  add_nonneg (indicator_nonneg (fun y _ => (phi_pos _ y).le) _)
    (indicator_nonneg (fun y _ => (phi_pos _ y).le) _)

theorem envelope_total (u w : ℝ) :
    Integrable (envelope u w) ∧ (∫ x, envelope u w x) = 1 := by
  have hu : Integrable upper := (phi_int 0).indicator measurableSet_Ici
  have hl : Integrable lower := (phi_int 0).indicator measurableSet_Ici.compl
  have hu' := hu.comp_sub_right (u+w)
  have hl' := hl.comp_sub_right (u-w)
  refine ⟨hu'.add hl',?_⟩
  unfold envelope
  rw [integral_add hu' hl',integral_sub_right_eq_self,integral_sub_right_eq_self,
    ← integral_add hu hl]
  have h : (fun x => upper x + lower x) = phi 0 := by
    funext x
    by_cases hx : x ∈ Ici (0:ℝ)
    · rw [upper,lower,indicator_of_mem hx,indicator_of_notMem (notMem_compl_iff.mpr hx),add_zero]
    rw [upper,lower,indicator_of_notMem hx,indicator_of_mem (show x ∈ (Ici (0:ℝ))ᶜ from hx),zero_add]
  rw [h,phi_total]

theorem translate_sq (hw : √2 ≤ w) (hx : w ≤ x) :
    phi 0 x * x^2 ≤ (w^2 * exp (-(w^2)/2)) * phi 0 (x-w) := by
  have hp : 0 < w := lt_of_lt_of_le (by positivity : (0:ℝ) < √2) hw
  have hs : 2 ≤ w^2 := by simpa using pow_le_pow_left₀ (Real.sqrt_nonneg 2) hw 2
  have ha : x ≤ w * exp (w*(x-w)/2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp.le)
    nlinarith [mul_le_mul_of_nonneg_right hs
      (sub_nonneg.mpr hx)]
  have hb := pow_le_pow_left₀ (hp.le.trans hx) ha 2
  rw [mul_pow,pow_two (exp _),← exp_add] at hb
  apply (mul_le_mul_of_nonneg_left hb (phi_pos 0 x).le).trans_eq
  simp only [phi,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  have he : -(x^2)/2 + (w*(x-w)/2+w*(x-w)/2) = -(w^2)/2 + -((x-w)^2)/2 := by ring
  have hh := congrArg Real.exp he
  rw [exp_add,exp_add (-(w^2)/2)] at hh
  convert congrArg (fun z => (√(2*π))⁻¹*w^2*z) hh using 1 <;> ring

theorem shift_zero (u x : ℝ) : phi u x = phi 0 (x-u) := by simp [phi,gaussianPDFReal]

theorem phi_even (x : ℝ) : phi 0 (-x) = phi 0 x := by simp [phi,gaussianPDFReal]

theorem tails (hw : √2 ≤ w) (hx : w ≤ |x-u|) (he : x ≠ u-w) :
    phi u x * (x-u)^2 ≤ (w^2*exp (-(w^2)/2)) * envelope u w x := by
  rw [shift_zero]
  rcases le_abs.mp hx with h|h
  · apply (translate_sq hw h).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold envelope
    rw [show x-u-w = x-(u+w) by ring,upper,indicator_of_mem
      (by simp only [mem_Ici]; linarith : x-(u+w) ∈ Ici (0:ℝ))]
    exact le_add_of_nonneg_right (indicator_nonneg (fun y _ => (phi_pos _ y).le) _)
  have h' : w ≤ -(x-u) := by linarith
  have ht := translate_sq hw h'
  rw [phi_even,neg_sq,show -(x-u)-w = -(x-(u-w)) by ring,phi_even] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold envelope
  rw [lower,indicator_of_mem (show x-(u-w) ∈ (Ici (0:ℝ))ᶜ by
    simp only [mem_compl_iff,mem_Ici,not_le]; exact sub_neg.mpr (lt_of_le_of_ne (by linarith) he))]
  exact le_add_of_nonneg_left (indicator_nonneg (fun y _ => (phi_pos _ y).le) _)

#print axioms envelope_total
#print axioms tails

end NonLocalLib.Application.G1.Threshold
