module

public import NonLocalLib.Application.E6FifthAbove
public import NonLocalLib.Application.E6ContinueLinear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Signed linear data by subtraction of nonnegative trajectories and uniform data stability. -/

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

-- claim: E6-t2-2@2
/-- At fixed order and power, data stability has no upper time cutoff. -/
theorem all_time_data (hm : 0 < m) (hu : FourierWeak hσ m f U) (hv : FourierWeak hσ m g V)
    (t : ℝ≥0) : dist (U t) (V t) ≤ dist f g := by
  obtain ⟨J,T,hT⟩ := E6EulerFlow.fractional (volume : Measure E) hσ
    (coefficient_pos (E:=E) hσ) hm
  rw [hu.identify hm hT, hv.identify hm hT]
  simpa only [NNReal.coe_one,one_mul] using (T.lipschitz t).dist_le_mul f g

-- claim: E6-t2-2@2
/-- Subtraction is used only for the linear power. Both components
have the same exponent, independent of their initial norms. -/
theorem signed_linear_strips {α : ℝ} (hm : mStar E σ < 1)
    (hr : ∀ f : State E, ∀ U, FourierWeak hσ 1 f U → Interior f U α)
    (hu : FourierWeak hσ 1 f U) :
    ∃ u : ℝ≥0 → E → ℝ, OnStrips α u ∧ ∀ t > (0:ℝ≥0), u t =ᵐ[volume] U t := by
  let z : supercritical E := ⟨(1,σ),hσ,hm⟩
  have hw (g : State E) : FourierWeak hσ 1 g (path E (z,g)) :=
    ((Variation.canonical (parameter z) g).2.2
      (fun h => (not_le.mpr hm h).elim)).toFourierWeak
  have hp : 0 ≤ f⁺ := posPart_nonneg f
  have hn : 0 ≤ f⁻ := negPart_nonneg f
  obtain ⟨u,hu',_,hr₁⟩ := hr _ _ (hw f⁺)
  obtain ⟨v,hv',_,hr₂⟩ := hr _ _ (hw f⁻)
  obtain ⟨J,T,hT⟩ := E6EulerFlow.fractional (volume : Measure E) hσ
    (coefficient_pos (E:=E) hσ) one_pos
  refine ⟨fun t x => u t x - v t x,?_,?_⟩
  · intro a ha
    obtain ⟨C,hc,hu₁⟩ := (hr₁ hp).1 a ha
    obtain ⟨D,hd,hu₂⟩ := (hr₂ hn).1 a ha
    refine ⟨C+D,add_pos hc hd,?_⟩
    intro s t hs ht x y
    rw [add_mul]
    exact (dist_sub_sub_le _ _ _ _).trans (add_le_add (hu₁ s t hs ht x y) (hu₂ s t hs ht x y))
  intro t ht
  have he : U t = path E (z,f⁺) t - path E (z,f⁻) t := by
    rw [hu.identify one_pos hT, (hw f⁺).identify one_pos hT, (hw f⁻).identify one_pos hT]
    have hh := Linear.sub hT (NNReal.coe_pos.mpr ht) f⁺ f⁻
    simpa only [Linear.S,Real.toNNReal_coe,posPart_sub_negPart] using hh
  rw [he]
  exact ((hu' t ht).sub (hv' t ht)).trans (Lp.coeFn_sub _ _).symm

#print axioms all_time_data
#print axioms signed_linear_strips

end NonLocalLib.Application.E6Fifth
