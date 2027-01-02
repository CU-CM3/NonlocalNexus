module

public import NonLocalLib.Application.E5FifthConstruction
public import NonLocalLib.Application.E5FifthStrips

/-! Pair uniqueness even when both traces and both fields may differ on time null sets. -/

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

omit [Nontrivial E] in
-- claim: E5-t2-1@2
/-- Changing a boundary representative preserves the same extension,
including the energy requirement over intervals reaching time zero. -/
theorem transfer_raw_pair (h : Agrees U V) (hw : RawEquations m U W) :
    RawEquations m V W := by
  constructor
  · filter_upwards [h, hw.1] with t ht hx hp
    rw [← ht hp]
    exact hx hp
  intro b hb
  refine ⟨(hw.2 b hb).1, ?_⟩
  intro η hη p u
  rw [← (hw.2 b hb).2 η hη p u]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Ioc] with t ht hmem
  rw [ht hmem.1]

-- claim: E5-t2-1@2
/-- Each energy pair lies in one time-a.e. class. The boundary has a
unique continuous representative with the initial norm bound, and the
extension is fixed even for competitors with only measurable traces. -/
theorem canonical_energy_pair (hm : 0 < m) (hf : MemLp (⇑f) ⊤ volume) :
    ∃ (U : ℝ≥0 → State E) (W : ℝ → Dir E),
      EnergyPath m f U ∧ RawEquations m U W ∧
      (∀ t, eLpNorm (⇑(U t)) ⊤ volume ≤ eLpNorm (⇑f) ⊤ volume) ∧
      ∀ V Z, EnergyTrace m f V → RawEquations m V Z →
        Agrees V U ∧ (Continuous V → V = U) ∧ (∀ᵐ t : ℝ, 0 < t → Z t = W t) := by
  obtain ⟨U,W,hU,hW,hb,hu,_⟩ := homogeneous_pair hm hf
  refine ⟨U,W,hU,hW,hb,?_⟩
  intro V Z hv hz
  obtain ⟨he,hc⟩ := hu V hv
  exact ⟨he,hc,extension_unique (transfer_raw_pair he hz) hW⟩

#print axioms transfer_raw_pair
#print axioms canonical_energy_pair

end NonLocalLib.Application.E5Fifth
