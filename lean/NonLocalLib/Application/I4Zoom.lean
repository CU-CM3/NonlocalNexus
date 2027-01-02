module

public import NonLocalLib.Application.I4FifthClosed
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I4 · The exceptional set on the unit trace ball

Published Theorem 3, Section 5. At a density point the exceptional
part of the rescaled unit ball has vanishing volume. No uniform
bound on the scalar normalization is needed for convergence in
measure or to identify an already strongly convergent trace.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I4.Exterior

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open FourierTransform TemperedDistribution Real
open scoped SchwartzMap ComplexConjugate ContDiff
open RadialDerivative FractionalObservation I3.Moment I3.Exterior Optimality
variable {n : ℕ} {s : ℝ}
local notation "X" => Space n
variable {U W : Set (Space n)}

def zoom (x : X) (r : ℝ) (z : X) := r • z + x

theorem zoom_volume (x : X) {r : ℝ} (hr : 0 < r) (E : Set X) :
    volume ((zoom x r) ⁻¹' E) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ X)⁻¹| * volume E := by
  change volume ((fun z : X => r • z) ⁻¹' ((fun t : X => t + x) ⁻¹' E)) = _
  rw [Measure.addHaar_preimage_smul volume hr.ne',measure_preimage_add_right]

theorem zoom_ball (x : X) {r : ℝ} (hr : 0 < r) :
    (zoom x r) ⁻¹' closedBall x r = closedBall 0 1 := by
  ext z
  simp only [mem_preimage,mem_closedBall,zoom,dist_eq_norm,add_sub_cancel_right,
    sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  simpa only [mul_one] using (show r * ‖z‖ ≤ r * 1 ↔ ‖z‖ ≤ 1 from mul_le_mul_iff_right₀ hr)

def exception (E : Set X) (x : X) (r : ℝ) :=
  (zoom x r) ⁻¹' Eᶜ ∩ closedBall 0 1

theorem exception_volume (E : Set X) (x : X) {r : ℝ} (hr : 0 < r) :
    volume (exception E x r) =
      volume (Eᶜ ∩ closedBall x r) / volume (closedBall x r) *
        volume (closedBall (0 : X) 1) := by
  have hn := (measure_closedBall_pos volume x hr).ne'
  have hf := (measure_closedBall_lt_top (μ := volume) (x := x) (r := r)).ne
  unfold exception
  rw [← zoom_ball x hr,← preimage_inter,zoom_volume x hr,zoom_volume x hr,
    mul_left_comm,ENNReal.div_mul_cancel hn hf]

theorem exceptional_limit {E : Set X} (hm : MeasurableSet E) (hp : 0 < volume E) :
    ∃ x ∈ E, Tendsto (fun r => volume (exception E x r)) (𝓝[>] 0) (𝓝 0) := by
  have hae := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hm.compl
  obtain ⟨x,hx,ht⟩ : ∃ x ∈ E, Tendsto
      (fun r => volume (Eᶜ ∩ closedBall x r) / volume (closedBall x r))
        (𝓝[>] 0) (𝓝 0) := by
    by_contra h
    apply hp.ne'
    apply measure_mono_null _ (ae_iff.mp hae)
    intro x hx hx'
    apply h
    exact ⟨x,hx,by simpa [hx] using hx'⟩
  have hh := ENNReal.Tendsto.mul_const ht
    (Or.inr (measure_closedBall_lt_top (μ := volume) (x := (0 : X)) (r := 1)).ne)
  rw [zero_mul] at hh
  refine ⟨x,hx,hh.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (exception_volume E x hr).symm

-- claim: I4-t3@2
/-- From a positive measurable zero set choose one center that works for
every sequence of shrinking radii, every scalar normalization and every
strong L² limit of the zero-extended normalized unit-ball traces. -/
theorem density_trace {u : X → ℂ} {E : Set X} (hm : MeasurableSet E)
    (hp : 0 < volume E) (hz : ∀ x ∈ E, u x = 0) :
    ∃ x ∈ E, ∀ (r : ℕ → ℝ), Tendsto r atTop (𝓝[>] 0) → ∀ (c : ℕ → ℂ)
      (v : ℕ → Data X) (w : Data X),
      (∀ i, ∀ᵐ z ∂volume, v i z = (closedBall (0 : X) 1).indicator
        (fun y => c i * u (zoom x (r i) y)) z) → Tendsto v atTop (𝓝 w) → w = 0 := by
  obtain ⟨x,hx,ht⟩ := exceptional_limit hm hp
  refine ⟨x,hx,?_⟩
  intro r hr c v w hv hw
  have h : TendstoInMeasure volume (fun i z => v i z) atTop (fun _ => (0:ℂ)) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ht.comp hr) (fun _ => bot_le)
    intro i
    apply measure_mono_ae
    filter_upwards [hv i] with z he hz'
    change ε ≤ dist (v i z) (0:ℂ) at hz'
    rw [he] at hz'
    have hne : (closedBall (0 : X) 1).indicator
        (fun y => c i * u (zoom x (r i) y)) z ≠ 0 := by
      intro hz''
      rw [hz'',dist_self] at hz'
      exact hε.not_ge hz'
    by_cases hb : z ∈ closedBall (0 : X) 1
    · refine ⟨?_,hb⟩
      intro he'
      exact hne (by rw [indicator_of_mem hb,hz _ he',mul_zero])
    exact (hne (indicator_of_notMem hb _)).elim
  have he := tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp hw) h
  apply Lp.ext
  exact he.trans (Lp.coeFn_zero ℂ 2 volume).symm

#print axioms density_trace

end NonLocalLib.Application.I4.Exterior
