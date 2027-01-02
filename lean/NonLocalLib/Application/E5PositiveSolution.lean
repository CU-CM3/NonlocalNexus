module

public import NonLocalLib.Application.E5EnergyPairUnique
public import NonLocalLib.Core.PositiveHolder
public import NonLocalLib.Application.E5FifthStrips

/-! Unique positive-time values for the canonical solution, including the zero datum. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Fifth
open MeasureTheory Filter Topology Real Set Module
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Core ImplicitFlow ContractiveExtension
open E5Harmonic E5Physical E5Raw E6Continue E6Continue.Spectral E6TimePairing
open E6Continue.Distribution
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m : ℝ} {f g : State E} {U V : ℝ≥0 → State E}
    {W Z : ℝ → Dir E}

-- claim: E5-t2-2@2
/-- One exponent works for the full solution class. At each positive
time continuity fixes the point values, even though the data and energy
equations specify only equivalence classes. -/
theorem positive_solution (p : powers E) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∀ f : State E, MemLp (⇑f) ⊤ volume → 0 ≤ f →
      ∃ (U : ℝ≥0 → State E) (W : ℝ → Dir E),
        EnergyPath p.val f U ∧ RawEquations p.val U W ∧
        (∀ t, (∫ x, U t x) = ∫ x, f x) ∧
        (∀ g V, EnergyPath p.val g V → ∀ t,
          (f ≤ g → U t ≤ V t) ∧ ‖U t - V t‖ ≤ ‖f - g‖) ∧
        ∃ u : ℝ≥0 → E → ℝ, E5Parabolic.OnStrips α u ∧
          ∀ t > (0:ℝ≥0), u t =ᵐ[volume] U t ∧ Continuous (u t) ∧
            (∀ v : E → ℝ, Continuous v → v =ᵐ[volume] U t → v = u t) ∧
            ∀ x, 0 ≤ u t x ∧ (0 < u t x ↔ f ≠ 0) := by
  obtain ⟨α,hα,hr⟩ := trace_properties p
  refine ⟨α,hα,?_⟩
  intro f hf hn
  obtain ⟨U,W,hu,hw,_,_⟩ := canonical_energy_pair (E5Harmonic.positive p) hf
  have realize : ∀ {g : State E} {V}, EnergyPath p.val g V → Realizes p.val g V V := by
    intro g V hv
    have he : Agrees V V := Eventually.of_forall fun _ _ => rfl
    exact ⟨hv.weak, he, fun _ hz => transfer he hz⟩
  obtain ⟨V,hv,hmass,hcomp,u,hreg,hs⟩ := hr f hf hn U hu.1
  have he := (realizes (E5Harmonic.positive p) hf hu.1).unique hv (realize hu)
  subst V
  refine ⟨U,W,hu,hw,hmass,fun _ _ hg => hcomp _ _ _ (realize hg),u,hreg,?_⟩
  intro t ht
  obtain ⟨C,_,hc⟩ := hreg t ht
  have hct := PositiveHolder.slice hα.1 (hc t t le_rfl le_rfl)
  exact ⟨(hs t ht).1,hct,fun v hv hev =>
    Measure.eq_of_ae_eq (hev.trans (hs t ht).1.symm) hv hct,(hs t ht).2⟩

#print axioms positive_solution

end NonLocalLib.Application.E5Fifth
