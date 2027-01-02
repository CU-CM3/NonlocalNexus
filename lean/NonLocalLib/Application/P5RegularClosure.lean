module

public import NonLocalLib.Application.P5GraphRealization
public import NonLocalLib.Application.P5Norm
public import NonLocalLib.Application.P5ZeroMass

/-!
# P5 · Integrable profiles and the two closures

Mengesha and Du (2014), pp. 164, 167, 169. The displacement
projection has a bounded inverse in the finite-mass case. It carries
the graph closure of the smooth test fields onto their L² closure.
This also fixes the domain of the inverse used in Theorem 3.5.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

theorem regular_graph (Ω : Set (V d)) (hm : Measurable ρ)
    (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hL : LocallyIntegrable (profile (d:=d) ρ) volume)
    (hK : HasCompactSupport (profile (d:=d) ρ)) :
    ∃ e : EnergySpace Ω ρ ≃L[ℝ] H Ω, ∀ z, e z = readField Ω ρ z := by
  have onto : Function.Surjective (readField Ω ρ) := by
    intro u
    exact ((displacement_domain Ω hm hp u).mp
      (integrable_bound Ω hm hp (profile_integrable hL hK) u).1).exists
  exact ⟨ContinuousLinearEquiv.ofBijective (readField Ω ρ)
    (LinearMap.ker_eq_bot.mpr (readField_injective Ω ρ)) (LinearMap.range_eq_top.mpr onto),
    fun _ => rfl⟩

theorem closure_transport (e : EnergySpace Ω ρ ≃L[ℝ] H Ω)
    (he : ∀ z, e z = readField Ω ρ z) (U : Set (V d)) (z : EnergySpace Ω ρ) :
    z ∈ admissible Ω U ρ ↔ e z ∈ inside Ω U := by
  have span : Submodule.span ℝ (smoothCore Ω U) = tests Ω U :=
    Submodule.span_eq (tests Ω U)
  unfold inside
  rw [span]
  change z ∈ closure ((readField Ω ρ) ⁻¹' smoothCore Ω U) ↔
    z ∈ (e.toHomeomorph ⁻¹' closure (smoothCore Ω U))
  rw [Homeomorph.preimage_closure]
  have eq : ⇑e.toHomeomorph = ⇑(readField Ω ρ) := funext he
  rw [eq]

-- claim: P5-result-4@2
/-- Lemma 2.10. The unrestricted energy space is all of L², with the
displacement projection a continuous linear equivalence. For the fixed
interior, its graph closure coincides under this equivalence with the
L² closure of the tests. The two-sided bounds use the bond seminorm. -/
theorem regular_closure (hΩ : IsOpen Ω) (hU : MeasurableSet U)
    (hc : IsCompact (closure U)) (hi : closure U ⊆ Ω)
    (hm : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hL : LocallyIntegrable (profile (d:=d) ρ) volume)
    (hK : HasCompactSupport (profile (d:=d) ρ)) (hs : PositiveMass d ρ) :
    (∀ u : H Ω, Integrable (squareDensity ρ u) (both Ω)) ∧
    (∃ e : EnergySpace Ω ρ ≃L[ℝ] H Ω, (∀ z, e z = readField Ω ρ z) ∧
      ∀ z, z ∈ admissible Ω U ρ ↔ e z ∈ inside Ω U) ∧
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z : admissible Ω U ρ,
      c * ‖disp Ω U ρ z‖ ≤ √(energy ρ (disp Ω U ρ z)) ∧
      √(energy ρ (disp Ω U ρ z)) ≤ C * ‖disp Ω U ρ z‖ := by
  obtain ⟨hall,c,C,hc',hle,hh⟩ := integrable_equivalence hΩ hU hc hi hm hp hL hK hs
  obtain ⟨e,he⟩ := regular_graph Ω hm hp hL hK
  exact ⟨fun u => (hall u).1,⟨e,he,closure_transport e he U⟩,
    c,C,hc',hle,fun z => hh z.val (stays z)⟩

#print axioms regular_closure

end NonLocalLib.Application.P5
