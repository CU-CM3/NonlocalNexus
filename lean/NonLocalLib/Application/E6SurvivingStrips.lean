module

public import NonLocalLib.Application.E6FifthAbove
public import NonLocalLib.Application.E5SharpStrips
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniqueness on every positive slice and a surviving solution with an initial jump. -/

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

-- claim: E6-t9-2@2
/-- The unit interval datum in dimension one with order and power one
survives up to time two. No common spatial Hölder constant can hold
even on the open interval from zero to two. -/
theorem surviving_jump :
    ∃ (f : State ℝ) (U : ℝ≥0 → State ℝ),
      InitialData 1 1 f ∧ FourierStrong E5Harmonic.oneOrder 1 f U ∧
      (∀ t, 0 ≤ U t) ∧ U 2 ≠ 0 ∧
      ∀ u : ℝ≥0 → ℝ → ℝ, (∀ t ∈ Ioo (0:ℝ≥0) 2, u t =ᵐ[volume] U t) →
        ∀ α > (0:ℝ), ∀ C : ℝ, ¬ ∀ t ∈ Ioo (0:ℝ≥0) 2, ∀ x y,
          dist (u t x) (u t y) ≤ C * dist x y ^ α := by
  obtain ⟨f,U,_,_,he,hu,hn,_,_⟩ := E5Fifth.indicator_solution one_pos
  let p : E5Harmonic.powers ℝ := ⟨1,by simp [E5Harmonic.powers]⟩
  have hF : FourierStrong E5Harmonic.oneOrder 1 f U :=
    E5Harmonic.Boundary.fourier (p := p) hu.weak.boundary
  refine ⟨f,U,?_,hF,hn,?_,?_⟩
  · intro hh
    simp at hh
    exact (not_le.mpr one_pos hh).elim
  · have hmass := mass_all one_pos (by simp [mStar]) hF.toFourierWeak 2
    intro hz
    rw [hz,integral_congr_ae (Lp.coeFn_zero _ _ _),integral_congr_ae he,
      integral_indicator measurableSet_Ioo] at hmass
    simp [Measure.real,Real.volume_Ioo] at hmass
  intro u h α ha C hc
  let r := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hp (n : ℕ) : (r n).toNNReal ∈ Ioo (0:ℝ≥0) 2 := by
    refine ⟨Real.toNNReal_pos.mpr (by unfold r; positivity),?_⟩
    have hr : r n ≤ 1 := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
    exact lt_of_le_of_lt (Real.toNNReal_le_toNNReal hr) (by simp)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun n => U (r n).toNNReal) atTop (𝓝 f) := by
    simpa only [Function.comp_def,Real.toNNReal_zero,hu.1.initial] using hu.1.start.tendsto.comp hr
  exact PositiveHolder.no_uniform_jump (C := C) (w := fun n => u (r n).toNNReal) ha he hl
    (fun n => h _ (hp n)) (fun n => hc _ (hp n))

-- claim: E6-t9-2@2
/-- Nonextinction and the initial trace assumption yield positive,
pointwise unique representatives and one exponent on all positive strips. -/
theorem surviving_strips (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hf : InitialData m σ f) (hu : FourierStrong hσ m f U)
    (hn : ∀ t, 0 ≤ U t) (hT : U t ≠ 0) :
    (
      ∃ (f : State ℝ) (U : ℝ≥0 → State ℝ),
        InitialData 1 1 f ∧ FourierStrong E5Harmonic.oneOrder 1 f U ∧
        (∀ t, 0 ≤ U t) ∧ U 2 ≠ 0 ∧
        ∀ u : ℝ≥0 → ℝ → ℝ, (∀ t ∈ Ioo (0:ℝ≥0) 2, u t =ᵐ[volume] U t) →
          ∀ α > (0:ℝ), ∀ C : ℝ, ¬ ∀ t ∈ Ioo (0:ℝ≥0) 2, ∀ x y,
            dist (u t x) (u t y) ≤ C * dist x y ^ α) ∧
    ∃ α ∈ Ioo (0:ℝ) 1, ∃ u : ℝ≥0 → E → ℝ,
      OnStrips α u ∧ ∀ s > (0:ℝ≥0), u s =ᵐ[volume] U s ∧ Continuous (u s) ∧
        (∀ v : E → ℝ, Continuous v → v =ᵐ[volume] U s → v = u s) ∧
        (s ≤ t → ∀ x, 0 < u s x) := by
  refine ⟨surviving_jump,?_⟩
  obtain ⟨α,hα,u,hreg,he,hp⟩ := alive_strips hσ hm hf hu hn hT
  refine ⟨α,hα,u,hreg,?_⟩
  intro s hs
  obtain ⟨_,_,hc⟩ := hreg s hs
  have hct := PositiveHolder.slice hα.1 (hc s s le_rfl le_rfl)
  exact ⟨he s hs,hct,fun v hv hev => Measure.eq_of_ae_eq (hev.trans (he s hs).symm) hv hct,
    hp s hs⟩

#print axioms surviving_jump
#print axioms surviving_strips

end NonLocalLib.Application.E6Fifth
