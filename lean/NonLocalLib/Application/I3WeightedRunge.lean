module

public import NonLocalLib.Application.I3FiniteRunge
import Mathlib.Tactic.Positivity

/-! Boundary weights and exact finite observations for Runge approximants. -/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Application.I3.Exterior
open NonLocalLib.Core RadialDerivative FractionalObservation Moment

variable {n : ℕ} {s : ℝ}
local notation "X" => Space n
variable {U W : Set (Space n)}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]

/-- A single error in the unweighted square norm controls all interior
weighted errors for which the inverse power has finite multiplier norm. -/
theorem weight_transfer (ho : IsOpen U) (x y : Data X) {ε : ℝ}
    (h : ‖restrictField s U y - x‖ < ε)
    (d : X → ℝ) (f : X → ℂ) (hx : ∀ᵐ z, z ∈ U → 0 < d z ∧ x z = (d z)^s • f z)
    {K : Set X} (hk : MeasurableSet K) (hi : K ⊆ U)
    (p r : ℝ≥0∞) [ENNReal.HolderTriple p 2 r]
    (hw : MemLp (fun z => (d z)^(-s)) p (volume.restrict K)) :
    eLpNorm (fun z => (d z)^(-s) • field s y z - f z) r (volume.restrict K) ≤
      eLpNorm (fun z => (d z)^(-s)) p (volume.restrict K) * ENNReal.ofReal ε := by
  let v := restrictField s U y - x
  let a := fun z => (d z)^(-s)
  have he : (fun z => (d z)^(-s) • field s y z - f z) =ᵐ[volume.restrict K] a • (⇑v) := by
    apply (ae_restrict_iff' hk).mpr
    filter_upwards [cut_ae ho.measurableSet (field s y),Lp.coeFn_sub (restrictField s U y) x,hx]
      with z hz h₀ h₁ h₂
    have hu := hi h₂
    obtain ⟨hd,he⟩ := h₁ hu
    change restrictField s U y z = _ at hz
    change _ = (d z)^(-s) • (restrictField s U y - x : Data X) z
    rw [h₀,Pi.sub_apply,hz,ite_eq_left hu,he,smul_sub,smul_smul,← Real.rpow_add hd,
      neg_add_cancel,Real.rpow_zero,one_smul]
  rw [eLpNorm_congr_ae he]
  apply (eLpNorm_smul_le_mul_eLpNorm (p:=p) (q:=2) hw.aestronglyMeasurable
    (Lp.stronglyMeasurable v).aestronglyMeasurable).trans
  apply mul_le_mul_right
  apply (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
  have h' := ENNReal.ofReal_le_ofReal h.le
  change ENNReal.ofReal ‖v‖ ≤ _ at h'
  rwa [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v)] at h'

-- claim: I3-t1-3@2
/-- The original square-integrable density with exact finite observations.
For a target d^s f this also controls d^(-s) u - f locally and, whenever
the inverse power is integrable to the required exponent, globally. -/
theorem weighted_runge (A : Data X →L[ℂ] G) [NeZero n] (hs : 0 < s) (hl : s < 1)
    (ho : IsOpen U) (hu : Bornology.IsBounded U) {V : Set X}
    (hv : IsOpen V) (hi : U ⊆ V) (hne : (V \ closure U).Nonempty)
    {q : X → ℂ} (he : MemLp q ⊤ (volume.restrict U))
    (unique : ∀ u : space s U, ∀ g : Data X,
      (∀ᵐ z, z ∈ U → g z = q z * field s u z) →
      (∀ φ : 𝓢(X,ℂ), Test U φ →
        Lp.toTemperedDistribution g φ = -realize (-s) (laplace s u) φ) → u = 0)
    (x : Data X) (hx : ∀ᵐ z, z ∉ U → x z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ y g : Data X, (∀ᵐ z, z ∉ V → field s y z = 0) ∧
      (∀ᵐ z, z ∈ U → g z = q z * field s y z) ∧
      (∀ φ : 𝓢(X,ℂ), Test U φ →
        Lp.toTemperedDistribution g φ = -realize (-s) (laplace s y) φ) ∧
      A (restrictField s U y) = A x ∧ ‖restrictField s U y - x‖ < ε ∧
      ∀ (d : X → ℝ) (f : X → ℂ), (∀ᵐ z, z ∈ U → 0 < d z ∧ x z = (d z)^s • f z) →
        ∀ K : Set X, MeasurableSet K → K ⊆ U →
          ∀ (p r : ℝ≥0∞) [ENNReal.HolderTriple p 2 r],
          MemLp (fun z => (d z)^(-s)) p (volume.restrict K) →
          eLpNorm (fun z => (d z)^(-s) • field s y z - f z) r (volume.restrict K) ≤
            eLpNorm (fun z => (d z)^(-s)) p (volume.restrict K) * ENNReal.ofReal ε := by
  obtain ⟨y,g,hy,hg,hp,hA,h⟩ := exact_observations A hs hl ho hu hv hi hne he unique x hx hε
  refine ⟨y,g,hy,hg,hp,hA,h,?_⟩
  intro d f hf K hk hi' p r inst hw
  exact weight_transfer ho x y h d f hf hk hi' p r hw

#print axioms weight_transfer
#print axioms weighted_runge

end NonLocalLib.Application.I3.Exterior
