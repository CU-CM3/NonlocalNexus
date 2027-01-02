module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Tactic.Positivity

/-! Hölder representatives on positive time strips and the obstruction at the initial trace. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Core.PositiveHolder
open MeasureTheory Filter Topology Real Set Metric
open scoped NNReal ENNReal

variable {X : Type*} [MetricSpace X] {α C : ℝ} {u v : ℝ≥0 → X → ℝ}

/-- A spatial modulus at each fixed time follows by restricting the joint estimate. -/
theorem slice (hα : 0 < α) {t : ℝ≥0}
    (h : ∀ x y, dist (u t x) (u t y) ≤ C * dist (t,x) (t,y) ^ α) :
    Continuous (u t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hl : Tendsto (fun y => C * dist (t,y) (t,x) ^ α) (𝓝 x) (𝓝 0) := by
    have H : Continuous (fun y => C * dist (t,y) (t,x) ^ α) :=
      continuous_const.mul (((continuous_const.prodMk continuous_id).dist
        continuous_const).rpow_const (fun _ => Or.inr hα.le))
    simpa only [dist_self, Real.zero_rpow hα.ne', mul_zero] using H.tendsto x
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => h y x) hl

variable [MeasurableSpace X] {μ : Measure X}

/-- Uniform spatial control along any positive-time sequence converging in
L¹ passes to a single full-measure subset at time zero. -/
theorem initial_modulus {f : Lp ℝ 1 μ} {F : ℕ → Lp ℝ 1 μ} {w : ℕ → X → ℝ}
    (ht : Tendsto F atTop (𝓝 f)) (hw : ∀ i, w i =ᵐ[μ] F i)
    (bound : ∀ i x y, dist (w i x) (w i y) ≤ C * dist x y ^ α) :
    ∃ S : Set X, (∀ᵐ x ∂μ, x ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ C * dist x y ^ α := by
  obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  let S := {x | Tendsto (fun i => w (k i) x) atTop (𝓝 (f x))}
  have hS : ∀ᵐ x ∂μ, x ∈ S := by
    have allw : ∀ᵐ x ∂μ, ∀ i, w i x = F i x := ae_all_iff.mpr hw
    filter_upwards [hk, allw] with x hx h
    exact hx.congr fun i => (h (k i)).symm
  refine ⟨S, hS, ?_⟩
  intro x hx y hy
  exact le_of_tendsto (Tendsto.dist hx hy) (Eventually.of_forall fun i => bound (k i) x y)

/-- Under a full support measure the slice is independent of all a.e. choices. -/
theorem slice_unique [μ.IsOpenPosMeasure] {t : ℝ≥0} (hα : 0 < α)
    (h : ∀ x y, dist (u t x) (u t y) ≤ C * dist (t,x) (t,y) ^ α)
    (hv : Continuous (v t)) (he : u t =ᵐ[μ] v t) : u t = v t :=
  Measure.eq_of_ae_eq he (slice hα h) hv

#print axioms slice_unique
#print axioms slice
#print axioms initial_modulus

end NonLocalLib.Core.PositiveHolder
