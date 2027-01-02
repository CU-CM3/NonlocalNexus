module

public import NonLocalLib.Application.E6FifthAbove
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Oddness of the original weak Fourier equation. Both the trace and the field change sign. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Fifth
open MeasureTheory Filter Topology Real Set Module
open E6Mild E6MildTests E6StepMoment E6StepIteration E6StepRows E6SmoothingEuler
open NonLocalLib.Core ImplicitFlow ContractiveExtension
open E6Continue E6Continue.Spectral E6Conservation
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {σ m : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {f g : State E} {U V : ℝ≥0 → State E}
    {t : ℝ≥0}

open E5Tests E6TimePairing

-- claim: E6-t2-2@2
/-- Oddness holds in the weak problem for every positive power. -/
theorem reflect_solution (hm : 0 < m) (hu : FourierWeak hσ m f U) :
    FourierWeak hσ m (-f) (fun t => -U t) := by
  obtain ⟨G,hG,hE⟩ := hu.energy
  refine ⟨congrArg Neg.neg hu.initial, hu.time.neg, fun t => -G t, ?_, ?_⟩
  · filter_upwards [hG] with t ht h
    obtain ⟨_,q,d,hq,hd⟩ := ht h
    have hc : Continuous (pressure m) :=
      ((continuous_rpow_const hm.le).comp (continuous_id.max continuous_const)).sub
        ((continuous_rpow_const hm.le).comp (continuous_id.neg.max continuous_const))
    refine ⟨hc.measurable.comp (Lp.stronglyMeasurable _).measurable,
      fun n => -q n, fun n => -d n, ?_, ?_⟩
    · simpa only [map_neg] using hq.neg
    filter_upwards [hd,Lp.coeFn_neg (U t.toNNReal)] with x hx he
    rw [Function.comp_apply,he,Pi.neg_apply]
    change Tendsto (fun n => -(q n).val x + -d n) atTop _
    have hodd (y : ℝ) : pressure m (-y) = -pressure m y := by
      simp only [pressure,neg_neg,neg_sub]
    rw [hodd]
    simpa only [neg_add, Function.comp_apply] using hx.neg
  intro a b ha hb
  obtain ⟨hmem,he⟩ := hE a b ha hb
  refine ⟨hmem.neg,?_⟩
  intro φ hd hk hz
  obtain ⟨W,hw,hl,hr,hi⟩ := he φ hd hk hz
  have hl' (t : ℝ) : lin volume (dt φ t) (-U t.toNNReal) = -lin volume (dt φ t) (U t.toNNReal) := by
    rw [lin,lin,← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_neg (U t.toNNReal)] with x hx
    rw [hx,Pi.neg_apply,neg_mul]
  refine ⟨W,hw,?_,?_,?_⟩
  · simp only [hl']
    exact hl.neg
  · simp only [inner_neg_left]
    exact hr.neg
  simp only [hl',inner_neg_left,integral_neg,hi]

#print axioms reflect_solution

end NonLocalLib.Application.E6Fifth
