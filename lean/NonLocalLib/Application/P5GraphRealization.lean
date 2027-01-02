module

public import NonLocalLib.Application.P5EnergyForm

/-!
# P5 · The Hilbert space of finite bond energy

Mengesha and Du (2014), §2, pp. 163–165, (2.1)–(2.2) and Theorem 2.2.
The displacement projection gives an exact realization of the space of
fields. Reversing both the bond and the displacement jump preserves each
projection. No integrability of the unweighted radial profile is used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

open JumpSpace

theorem readField_injective (Ω : Set (V d)) (ρ : ℝ → ℝ) :
    Function.Injective (readField Ω ρ) := by
  intro z v h
  change z.val.fst = v.val.fst at h
  have hz : (z.val.snd : V d × V d → ℝ) =ᵐ[both Ω]
      jump (bondCoefficient ρ) z.val.fst := z.property
  have hv : (v.val.snd : V d × V d → ℝ) =ᵐ[both Ω]
      jump (bondCoefficient ρ) v.val.fst := v.property
  rw [h] at hz
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext h (Lp.ext (hz.trans hv.symm))

theorem displacement_domain (Ω : Set (V d)) (hm : Measurable ρ)
    (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r) (u : H Ω) :
    Integrable (squareDensity ρ u) (both Ω) ↔
      ∃! z : EnergySpace Ω ρ, readField Ω ρ z = u := by
  constructor
  · intro hu
    obtain ⟨q,hq,_⟩ := ((energy_inner Ω hm hp).2.1 u).mp hu
    let z : EnergySpace Ω ρ := ⟨WithLp.toLp 2 (u,q),hq⟩
    exact ⟨z,rfl,fun _ hv => readField_injective Ω ρ hv⟩
  · rintro ⟨z,rfl,_⟩
    exact energy_finite hm hp z

-- claim: P5-result-2@2
/-- Theorem 2.2, p. 165. The complete real inner product space maps
injectively onto exactly the L² displacements of finite projected energy.
The mixed inner product and squared norm are the integrals of (2.1)–(2.2).
The theorem holds even for a measurable nonnegative kernel without a
finite mass assumption. -/
theorem hilbert_realization (Ω : Set (V d)) (hm : Measurable ρ)
    (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r) :
    CompleteSpace (EnergySpace Ω ρ) ∧
    Function.Injective (readField Ω ρ) ∧
    (∀ u : H Ω, Integrable (squareDensity ρ u) (both Ω) ↔
      ∃! z : EnergySpace Ω ρ, readField Ω ρ z = u) ∧
    (∀ z v : EnergySpace Ω ρ, ⟪z,v⟫ =
      ⟪readField Ω ρ z,readField Ω ρ v⟫ + paired ρ (readField Ω ρ z) (readField Ω ρ v)) ∧
    ∀ z : EnergySpace Ω ρ, ‖z‖ ^ 2 =
      ‖readField Ω ρ z‖ ^ 2 + energy ρ (readField Ω ρ z) := by
  obtain ⟨hc,_,hi,hn⟩ := energy_inner Ω hm hp
  exact ⟨hc,readField_injective _ _,displacement_domain Ω hm hp,hi,hn⟩

#print axioms hilbert_realization

end NonLocalLib.Application.P5
