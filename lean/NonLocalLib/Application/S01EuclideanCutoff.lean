module

public import NonLocalLib.Application.S01MeshPaths
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S01 · the cutoff mass budget for bounded volume

An ambient finite observation measure dominated by Euclidean volume
suffices. Ball volume controls all pairs in the inner plateau.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S01

open Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open MeasureTheory JumpForm Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {a R : ℕ → ℝ} {A : ℝ}

local notation "ν" => μ.prod μ

/-- Measure of pairs at distance below the reciprocal scale. -/
theorem near_volume (dom : μ ≤ volume) {r : ℝ} (hr : 0 < r) :
    (μ.prod μ).real {z : E × E | dist z.1 z.2 < r⁻¹} * r ^ finrank ℝ E ≤
      μ.real univ * volume.real (ball (0 : E) 1) := by
  let S := {z : E × E | dist z.1 z.2 < r⁻¹}
  have hs : MeasurableSet S :=
    measurableSet_lt (measurable_fst.dist measurable_snd) measurable_const
  let g : E × E → ℝ := S.indicator fun _ => 1
  have h : Integrable g ν := (integrable_const _).indicator hs
  have eq : (μ.prod μ).real S = ∫ z, g z ∂ν := by
    simp only [g, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  let V := volume.real (ball (0 : E) 1)
  have row (x : E) : (∫ y, g (x, y) ∂μ) ≤ r⁻¹ ^ finrank ℝ E * V := by
    have same (y : E) : g (x,y) = (ball x r⁻¹).indicator (fun _ => (1:ℝ)) y := by
      simp [g, S, indicator, dist_comm x y]
    simp_rw [same]
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
    apply le_trans _ (Measure.addHaar_real_closedBall volume x (inv_pos.mpr hr).le).le
    exact ENNReal.toReal_mono measure_closedBall_lt_top.ne
      ((dom _).trans (measure_mono ball_subset_closedBall))
  have le : (μ.prod μ).real S ≤ μ.real univ * (r⁻¹ ^ finrank ℝ E * V) := by
    rw [eq, integral_prod _ h]
    simpa only [integral_const, smul_eq_mul] using
      (integral_mono h.integral_prod_left (integrable_const _)
        (show (fun x => ∫ y, g (x,y) ∂μ) ≤ fun _ => r⁻¹ ^ finrank ℝ E * V from row))
  apply (mul_le_mul_of_nonneg_right le (pow_nonneg hr.le (finrank ℝ E))).trans_eq
  rw [inv_pow, mul_assoc, mul_right_comm _ V, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

/-- An upper comparison of order d+2s, s≤1, gives the geometric budget. -/
theorem euclidean_scale (dom : μ ≤ volume) (hA : 0 ≤ A) {s : ℝ} (hs : s ≤ 1)
    (hr : ∀ n, 1 ≤ R n)
    (cap : ∀ n, a n ≤ A * R n ^ ((finrank ℝ E : ℝ) + 2 * s)) :
    Scale μ (fun z : E × E => dist z.1 z.2) a R (finrank ℝ E) A
      (μ.real univ * volume.real (ball (0 : E) 1)) := by
  have pos (n : ℕ) := lt_of_lt_of_le one_pos (hr n)
  refine ⟨measurable_fst.dist measurable_snd, pos, ?_, hA, fun n => near_volume dom (pos n)⟩
  intro n
  apply (cap n).trans
  apply mul_le_mul_of_nonneg_left _ hA
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (hr n)
  push_cast
  linarith

end NonLocalLib.Application.S01
