module

public import NonLocalLib.Application.B2BoundaryProblems
public import NonLocalLib.Core.CouplingDrift
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith

/-!
# B2 · Poincaré estimate from the geometry of the bond measure

Tao, Tian and Du, §3.1. Compare the oriented transport and the mixing
pairs against the symmetrized physical kernel in (3.8). The estimate
does not require a positive uniform lower bound on the horizon.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B2

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {r : E → ℝ} {q : E → ℝ → ℝ} {δ : ℝ}

open Coupling

def weight (q : E → ℝ → ℝ) (z : E × E) : ℝ≥0 :=
  Real.toNNReal (kernel q z.1 z.2)

def bonds (Ω : Set E) (q : E → ℝ → ℝ) :=
  ((reg Ω).prod (reg Ω)).withDensity (fun z => (weight q z : ℝ≥0∞))

theorem Rows.measurable_weight (h : Rows Ω r q δ) : Measurable (weight q) := by
  have hm : Measurable (fun p : E × E => q p.1 ‖p.2-p.1‖) :=
    h.kernel.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst).norm)
  have hn : Measurable (fun p : E × E => q p.2 ‖p.2-p.1‖) :=
    h.kernel.comp (measurable_snd.prodMk (measurable_snd.sub measurable_fst).norm)
  exact ((hm.add hn).div_const 2).real_toNNReal

theorem Rows.weighted (h : Rows Ω r q δ) (u : State Ω q) :
    Integrable (jumpSq (J Ω q u)) (bonds Ω q) ∧
    (∫ z, jumpSq (J Ω q u) z ∂bonds Ω q) = ‖G Ω q u‖ ^ 2 := by
  let _ := h.finite
  have he : (fun z => weight q z • jumpSq (J Ω q u) z) =ᵐ[(reg Ω).prod (reg Ω)]
      density q (J Ω q u) (J Ω q u) := by
    have hs : ∀ᵐ x ∂reg Ω, x ∈ Ω := ae_restrict_mem h.domain.measurableSet
    filter_upwards [JumpSpace.endpoints hs] with p hp
    have hk : 0 ≤ B2.kernel q p.1 p.2 :=
      div_nonneg (add_nonneg ((h.radial _ hp.1).nonneg _ (norm_nonneg _))
        ((h.radial _ hp.2).nonneg _ (norm_nonneg _))) zero_le_two
    change (weight q p : ℝ) * _ = _
    rw [weight,Real.coe_toNNReal _ hk,jumpSq,sq,density]
  obtain ⟨hi,eq⟩ := h.pairing u u
  refine ⟨(integrable_withDensity_iff_integrable_smul h.measurable_weight).mpr
    (hi.congr he.symm),?_⟩
  rw [← real_inner_self_eq_norm_sq,eq,bonds,
    integral_withDensity_eq_integral_toReal_smul h.measurable_weight.coe_nnreal_ennreal
      (ae_of_all _ fun _ => ENNReal.coe_lt_top)]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [ENNReal.coe_toReal]
  exact hz

variable [IsFiniteMeasure (reg Ω)] {ν : Measure E} [IsProbabilityMeasure ν]
  {π : Measure (E × E)}

-- claim: B2-result-1@3
/-- Squared version of (3.12) on the zero-integral graph. The constant is
explicit in the four transport parameters and independent of the field. -/
theorem mean_poincare (h : Rows Ω r q δ) (d : Drift (reg Ω) ν π (bonds Ω q)) :
    ∀ u ∈ (mass Ω q).ker, ‖J Ω q u‖ ^ 2 ≤ d.constant * ‖G Ω q u‖ ^ 2 := by
  intro u hu
  change mass Ω q u = 0 at hu
  rw [mass_eq] at hu
  obtain ⟨hi,he⟩ := h.weighted u
  have hp := poincare d (Lp.memLp (J Ω q u)) hu hi
  rw [he] at hp
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simpa only [Real.inner_apply,← sq] using hp

#print axioms mean_poincare

end NonLocalLib.Application.B2
