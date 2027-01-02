module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squared differences and centering under a second law

All moments below are Bochner integrals. The reference measure for the
field need not be normalized. The anchor measure is a probability.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Core.Coupling
open MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {π W : Measure (X × X)} {f : X → ℝ}

def jumpSq (f : X → ℝ) (z : X × X) := (f z.2 - f z.1) ^ 2

theorem shifted_square [IsFiniteMeasure μ] (hf : MemLp f 2 μ) (a : ℝ) :
    (∫ x, (f x - a) ^ 2 ∂μ) =
      (∫ x, f x ^ 2 ∂μ) - 2 * a * (∫ x, f x ∂μ) + μ.real univ * a ^ 2 := by
  have hi := hf.integrable (by norm_num)
  have he (x : X) : (f x - a) ^ 2 = f x ^ 2 - (2*a) * f x + a ^ 2 := by ring
  simp_rw [he]
  rw [integral_add (show Integrable (fun x => f x ^ 2 - 2*a*f x) μ from
    hf.integrable_sq.sub (hi.const_mul _)) (integrable_const _),
    integral_sub hf.integrable_sq (hi.const_mul _),integral_const_mul,integral_const,
    smul_eq_mul]

theorem mean_minimal [IsFiniteMeasure μ] (hf : MemLp f 2 μ)
    (hz : ∫ x, f x ∂μ = 0) (a : ℝ) :
    (∫ x, f x ^ 2 ∂μ) ≤ ∫ x, (f x - a) ^ 2 ∂μ := by
  rw [shifted_square hf,hz,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (sq_nonneg _))

theorem variance_identity [IsProbabilityMeasure ν] (hf : MemLp f 2 ν)
    (hi : Integrable (jumpSq f) (ν.prod ν)) :
    (∫ z, jumpSq f z ∂ν.prod ν) =
      2 * (∫ x, (f x - (∫ y, f y ∂ν)) ^ 2 ∂ν) := by
  have hm : ν.real univ = 1 := by simp [Measure.real]
  have he (x : X) : (∫ y, jumpSq f (x,y) ∂ν) =
      (∫ y, f y ^ 2 ∂ν) - (2 * (∫ y, f y ∂ν)) * f x + f x ^ 2 := by
    simp only [jumpSq,shifted_square hf,hm]
    ring
  rw [integral_prod _ hi]
  simp_rw [he]
  have h1 := hf.integrable (by norm_num)
  rw [integral_add (show Integrable (fun x => (∫ y, f y ^ 2 ∂ν) - (2 * (∫ y, f y ∂ν)) * f x) ν from
    (integrable_const _).sub (h1.const_mul _)) hf.integrable_sq,
    integral_sub (integrable_const _) (h1.const_mul _),integral_const_mul,
    integral_const,smul_eq_mul,shifted_square hf,hm]
  ring

theorem sq_cost_control {C : ℝ} (h : π ≤ ENNReal.ofReal C • W)
    (hc : 0 ≤ C) (hi : Integrable (jumpSq f) W) :
    Integrable (jumpSq f) π ∧
    (∫ z, jumpSq f z ∂π) ≤ C * (∫ z, jumpSq f z ∂W) := by
  have hu := hi.smul_measure (ENNReal.ofReal_ne_top (r:=C))
  refine ⟨hu.mono_measure h,?_⟩
  have hv := integral_mono_measure h (ae_of_all _ fun z => show 0 ≤ jumpSq f z from sq_nonneg _) hu
  rwa [integral_smul_measure,ENNReal.toReal_ofReal hc,smul_eq_mul] at hv

#print axioms variance_identity
#print axioms mean_minimal
#print axioms sq_cost_control

end NonLocalLib.Core.Coupling
