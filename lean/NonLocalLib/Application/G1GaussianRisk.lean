module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Risks in the standardized Gaussian sequence model. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1.Threshold
open ProbabilityTheory MeasureTheory Real Filter Topology Set
open scoped ENNReal NNReal Classical

variable {a u w x t m : ℝ} {D : ℝ → ℝ}

def phi (u : ℝ) := gaussianPDFReal u 1

theorem phi_pos (u x : ℝ) : 0 < phi u x := gaussianPDFReal_pos _ _ _ one_ne_zero

theorem phi_int (u : ℝ) : Integrable (phi u) := integrable_gaussianPDFReal _ _

theorem phi_total (u : ℝ) : (∫ x, phi u x) = 1 := by
  simpa [phi] using (integral_gaussianReal_eq_integral_smul (μ:=u)
    (f:=fun _ => (1:ℝ)) (v:=1) one_ne_zero).symm

theorem variance (u : ℝ) :
    Integrable (fun x => phi u x * (x-u)^2) ∧
    (∫ x, phi u x * (x-u)^2) = 1 := by
  let ν := gaussianReal u 1
  have hv : (∫ x, (x-u)^2 ∂ν) = 1 := by
    have h := variance_fun_id_gaussianReal (μ:=u) (v:=1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa only [integral_id_gaussianReal,NNReal.coe_one] using h
  rw [integral_gaussianReal_eq_integral_smul (v:=1) one_ne_zero] at hv
  simp only [smul_eq_mul] at hv
  refine ⟨?_,hv⟩
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans hv)

def loss (D : ℝ → ℝ) (u x : ℝ) := phi u x * (D x-u)^2

def risk (D : ℝ → ℝ) (u : ℝ) := ∫ x, loss D u x

def Admissible (D : ℝ → ℝ) : Prop := Measurable D ∧ ∀ u, Integrable (loss D u)

theorem loss_nn (D : ℝ → ℝ) (u x : ℝ) : 0 ≤ loss D u x :=
  mul_nonneg (phi_pos u x).le (sq_nonneg _)

theorem risk_nn (D : ℝ → ℝ) (u : ℝ) : 0 ≤ risk D u := integral_nonneg (loss_nn D u)

def cutoff (soft : Bool) (t x : ℝ) : ℝ :=
  if t ≤ |x| then if soft then (if 0 ≤ x then x-t else x+t) else x else 0

theorem cutoff_meas (soft : Bool) (t : ℝ) : Measurable (cutoff soft t) := by
  unfold cutoff
  apply Measurable.ite (measurableSet_le measurable_const (continuous_abs.measurable)) _ measurable_const
  split_ifs
  · exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      (measurable_id.sub_const t) (measurable_id.add_const t)
  · exact measurable_id

theorem cutoff_gap (soft : Bool) (ht : 0 ≤ t) (x : ℝ) :
    |cutoff soft t x - x| ≤ t := by
  unfold cutoff
  split_ifs <;> simp_all [abs_le]
  grind

theorem wide (soft : Bool) (ht : 0 ≤ t) (u x : ℝ) :
    loss (cutoff soft t) u x ≤ (t^2+t)*phi u x + (1+t)*(phi u x * (x-u)^2) := by
  have h₀ : |cutoff soft t x-u| ≤ t+|x-u| :=
    (abs_sub_le _ x _).trans (add_le_add (cutoff_gap soft ht x) le_rfl)
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
  rw [sq_abs,add_sq,sq_abs] at h₁
  have h₂ : (cutoff soft t x-u)^2 ≤ t^2+t+(1+t)*(x-u)^2 := by
    have h := mul_nonneg ht (sq_nonneg (|x-u|-1))
    rw [sub_sq,sq_abs] at h
    nlinarith
  exact (mul_le_mul_of_nonneg_left h₂ (phi_pos u x).le).trans_eq (by ring)

theorem broad_risk (soft : Bool) (ht : 0 ≤ t) :
    Admissible (cutoff soft t) ∧ ∀ u, risk (cutoff soft t) u ≤ (t+1)^2 := by
  have hj (u : ℝ) := ((phi_int u).const_mul (t^2+t)).add ((variance u).1.const_mul (1+t))
  have hi (u : ℝ) : Integrable (loss (cutoff soft t) u) := by
    have hm := cutoff_meas soft t
    apply (hj u).mono_nonneg _ (Eventually.of_forall (loss_nn _ _))
      (Eventually.of_forall (wide soft ht u))
    apply Measurable.aestronglyMeasurable
    unfold loss phi gaussianPDFReal
    fun_prop
  refine ⟨⟨cutoff_meas soft t,hi⟩,?_⟩
  intro u
  apply (integral_mono (hi u) (hj u) (wide soft ht u)).trans_eq
  simp only [Pi.add_apply]
  rw [integral_add ((phi_int u).const_mul _) ((variance u).1.const_mul _),
    integral_const_mul,integral_const_mul,phi_total,(variance u).2]
  ring

#print axioms variance
#print axioms broad_risk

end NonLocalLib.Application.G1.Threshold
