module

public import NonLocalLib.Application.P1CutGeometry
public import NonLocalLib.Application.P1RegionalForce

/-!
# P1 · Interior tractions and the reference area

Silling (2000), §7. In a homogeneous deformation the bond force is
a function of the reference separation alone. The finite-body formula
uses both endpoints. Only on an interior patch can the depth be replaced
by the entire positive normal advance.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P1

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

open Function

def traction (μ : Measure E) (Ω : Set E) (n : E →L[ℝ] ℝ) (ν x : E) (F : E → E) :=
  ∫ s : ℝ, ∫ y, ray Ω n ν x F s y ∂μ

def positiveMoment (μ : Measure E) (n : E →L[ℝ] ℝ) (F : E → E) :=
  ∫ z, max (n z) 0 • F z ∂μ

def FullDepth (Ω : Set E) (n : E →L[ℝ] ℝ) (ν x : E) (F : E → E) :=
  ∀ z, F z ≠ 0 → ∀ s ∈ Icc 0 (n z), x - s • ν ∈ Ω ∧ x - s • ν + z ∈ Ω

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem homogeneous_bond (f : E → E → E) (A : E →L[ℝ] E) (a x y : E) :
    pair f (fun q => A q + a) x y = f (A (y-x)) (y-x) := by
  simp [pair]

theorem interior_moment (μ : Measure E) [SFinite μ] [μ.IsAddLeftInvariant]
    (Ω : Set E) (hΩ : MeasurableSet Ω) (n : E →L[ℝ] ℝ) (ν x : E) (hn : n ν = 1)
    (F : E → E) (hf : Measurable F) (hm : Integrable (fun z => max (n z) 0 * ‖F z‖) μ)
    (h : FullDepth Ω n ν x F) :
    traction μ Ω n ν x F = positiveMoment μ n F := by
  rw [traction,(ray_moment μ Ω hΩ n ν x hn F hf hm).2,positiveMoment]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : F z = 0
  · rw [hz,smul_zero,smul_zero]
  have he : depths Ω n ν x z = Icc 0 (n z) :=
    Set.Subset.antisymm (fun _ hs => hs.1) (fun s hs => ⟨hs,h z hz s hs⟩)
  rw [he, Real.volume_real_Icc,sub_zero]

-- claim: P1-result-2@2
/-- At each cut point the two endpoint restrictions produce a depth
factor. In an interior patch the total force divided by the finite
positive reference area equals the same normal moment as the local
traction. Here n is the normal coordinate and ν its unit ray direction. -/
theorem plane_traction (μ : Measure E) [SFinite μ] [μ.IsAddLeftInvariant]
    (Ω : Set E) (hΩ : MeasurableSet Ω) (n : E →L[ℝ] ℝ) (ν : E) (hn : n ν = 1)
    (F : E → E) (hf : Measurable F) (hm : Integrable (fun z => max (n z) 0 * ‖F z‖) μ) :
    (∀ x, Integrable (uncurry (sweep Ω n ν x F)) (μ.prod volume) ∧
      traction μ Ω n ν x F = ∫ z, volume.real (depths Ω n ν x z) • F z ∂μ) ∧
    ∀ (area : Measure E) (A : Set E), MeasurableSet A → 0 < area.real A →
      (∀ x ∈ A, FullDepth Ω n ν x F) →
      (∀ x ∈ A, traction μ Ω n ν x F = positiveMoment μ n F) ∧
      (area.real A)⁻¹ • (∫ x in A, traction μ Ω n ν x F ∂area) = positiveMoment μ n F := by
  refine ⟨fun x => ray_moment μ Ω hΩ n ν x hn F hf hm,?_⟩
  intro area A hA ha h
  have he (x : E) (hx : x ∈ A) := interior_moment μ Ω hΩ n ν x hn F hf hm (h x hx)
  refine ⟨he,?_⟩
  rw [setIntegral_congr_fun hA (show EqOn (fun x => traction μ Ω n ν x F)
    (fun _ => positiveMoment μ n F) A from fun x hx => he x hx),setIntegral_const,
    inv_smul_smul₀ ha.ne']

#print axioms homogeneous_bond
#print axioms plane_traction

end NonLocalLib.Application.P1
