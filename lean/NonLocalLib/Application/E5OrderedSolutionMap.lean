module

public import NonLocalLib.Application.E5FifthConstruction
public import NonLocalLib.Application.E5FifthStrips

/-! A single construction for all bounded signed data, with comparison between any two times. -/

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

-- claim: E5-t3-2@2
/-- Construct the boundary and bulk maps simultaneously on all bounded
integrable data. Ordered distance cannot increase between any two times. -/
theorem ordered_solution_map (hm : 0 < m) :
    let X := {f : State E // MemLp (⇑f) ⊤ volume}
    ∃ (S : X → ℝ≥0 → State E) (P : X → ℝ → Dir E),
      (∀ f : X, EnergyPath m f.val (S f) ∧ RawEquations m (S f) (P f) ∧
        ∀ t, MemLp (⇑(S f t)) ⊤ volume ∧
          eLpNorm (⇑(S f t)) ⊤ volume ≤ eLpNorm (⇑f.val) ⊤ volume) ∧
      ∀ f g : X, ∀ s t : ℝ≥0, s ≤ t →
        ‖Lp.posPart (S f t - S g t)‖ ≤ ‖Lp.posPart (S f s - S g s)‖ ∧
        ‖Lp.posPart (S f s - S g s)‖ ≤ ‖Lp.posPart (f.val - g.val)‖ := by
  intro X
  choose S P h using fun f : X => homogeneous_pair hm f.property
  refine ⟨S, P, fun f => ⟨(h f).1, (h f).2.1, fun t => ?_⟩, ?_⟩
  · have H := (h f).2.2.1 t
    exact ⟨(memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).mpr
      (H.trans_lt f.property.eLpNorm_lt_top), H⟩
  intro f g s t hst
  have h₁ := (h f).1
  have h₂ := (h g).1
  have mono : ∀ r t : ℝ≥0, r ≤ t →
      ‖Lp.posPart (S f t - S g t)‖ ≤ ‖Lp.posPart (S f r - S g r)‖ := by
    intro r t hrt
    rcases hrt.eq_or_lt with he | hl
    · rw [he]
    exact physical_comparison hm h₁.weak h₂.weak hl
  refine ⟨mono s t hst, ?_⟩
  have H := mono 0 s bot_le
  rwa [h₁.1.initial,h₂.1.initial] at H

#print axioms ordered_solution_map

end NonLocalLib.Application.E5Fifth
