module

public import NonLocalLib.Core.PowerTail
public import NonLocalLib.Application.N11Quadrature
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Moment quadrature for a signed amplitude times a fractional distance power. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.FractionalRule
open MeasureTheory Filter Finset Real
open NonLocalLib.Core.PowerTail

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {w z : X → ℝ} {r q : ℝ} {k : ℕ}

structure Patch (μ : Measure X) (w z : X → ℝ) (r q : ℝ) : Prop where
  weight : Measurable w
  variableMap : Measurable z
  bounded : ∀ᵐ x ∂μ, |w x| ≤ 1 ∧ |z x| ≤ r*q

structure Rule (μ ν : Measure X) (w z : X → ℝ) (r q : ℝ) (k : ℕ) : Prop where
  radius : 0 ≤ r
  analytic : r < 1
  contraction : 0 ≤ q
  strict : q < 1
  domain : Patch μ w z r q
  samples : Patch ν w z r q
  moments : ∀ i < 2*k, (∫ x, w x * z x ^ i ∂μ) = ∫ x, w x * z x ^ i ∂ν

def kernel (a : ℝ) (w z : X → ℝ) (x : X) := w x * (1+z x)^a

def series (a : ℝ) (m : ℕ) (w z : X → ℝ) (x : X) :=
  ∑ i ∈ range m, (binomialSeries ℝ a).coeff i * (w x * z x^i)

theorem approx_integral (h : Patch μ w z r q)
    (hr : 0 ≤ r) (hl : r < 1) (hq : 0 ≤ q) (hu : q ≤ 1) (a : ℝ) (m : ℕ) :
    |(∫ x, kernel a w z x ∂μ) -
      ∑ i ∈ range m, (binomialSeries ℝ a).coeff i * ∫ x, w x * z x ^ i ∂μ| ≤
        majorant a r * q^m := by
  have hi (i : ℕ) : Integrable (fun x => w x * z x ^ i) μ := by
    apply (integrable_const (1:ℝ)).mono'
      (h.weight.mul (h.variableMap.pow_const i)).aestronglyMeasurable
    filter_upwards [h.bounded] with x hx
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (by positivity) hx.1).trans
      (pow_le_one₀ (abs_nonneg _) (hx.2.trans ((mul_le_of_le_one_right hr hu).trans hl.le)))
  have hm (i : ℕ) (_ : i ∈ range m) := (hi i).const_mul ((binomialSeries ℝ a).coeff i)
  have hs : Integrable (series a m w z) μ := integrable_finsetSum _ hm
  have he : (∫ x, series a m w z x ∂μ) =
      ∑ i ∈ range m, (binomialSeries ℝ a).coeff i * ∫ x, w x * z x ^ i ∂μ := by
    unfold series
    rw [integral_finsetSum _ hm]
    simp only [integral_const_mul]
  have hb : ∀ᵐ x ∂μ, ‖kernel a w z x - series a m w z x‖ ≤ majorant a r * q^m := by
    filter_upwards [h.bounded] with x hx
    have H : series a m w z x = w x * ∑ i ∈ range m, term a (z x) i := by
      unfold series term
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [kernel,H,← mul_sub,Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx.1).trans (uniform_tail a hr hl hq hu hx.2 m)
  have hk : Measurable (kernel a w z) := h.weight.mul ((measurable_const.add h.variableMap).pow_const a)
  have hint : Integrable (kernel a w z - series a m w z) μ :=
    (integrable_const _).mono' (hk.aestronglyMeasurable.sub hs.aestronglyMeasurable) hb
  have hk' : Integrable (kernel a w z) μ := by simpa only [sub_add_cancel] using hint.add hs
  rw [← he,← integral_sub hk' hs,← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le (integrable_const _) hb

-- claim: N11-t9@2
/-- Uniform error for a real power, including the genuine exponent
-(1+s) of the squared distance in two space dimensions. -/
theorem power_error (h : Rule μ ν w z r q k) (a : ℝ) :
    |(∫ x, kernel a w z x ∂μ) - ∫ x, kernel a w z x ∂ν| ≤
      2 * majorant a r * q^(2*k) := by
  have hl := abs_le.mp (approx_integral h.domain h.radius h.analytic h.contraction h.strict.le a (2*k))
  have hr := abs_le.mp (approx_integral h.samples h.radius h.analytic h.contraction h.strict.le a (2*k))
  have hv := sum_congr (s₁:=range (2*k)) rfl fun i hi =>
    congrArg ((binomialSeries ℝ a).coeff i * ·) (h.moments i (mem_range.mp hi))
  rw [hv] at hl
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms power_error

end NonLocalLib.Application.N11.FractionalRule
