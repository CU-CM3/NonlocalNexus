module

public import NonLocalLib.Application.P5RegularClosure
public import NonLocalLib.Application.P5SignedForm
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# P5 · The leading and perturbing maps on the test closure

The integrable case of §3.2, Mengesha and Du (2014). Pull the projected
jump back along the graph equivalence. Its negative Gram operator is the
leading map. The signed right hand side comes from the actual double
integral by Riesz representation on the same closed subspace.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

theorem lift_inside (e : EnergySpace Ω ρ ≃L[ℝ] H Ω)
    (he : ∀ z, e z = readField Ω ρ z) (U : Set (V d)) :
    ∃ T : inside Ω U →L[ℝ] admissible Ω U ρ, ∀ u, disp Ω U ρ (T u) = u.val := by
  let G := e.symm.toContinuousLinearMap.comp (inside Ω U).subtypeL
  have mem (u : inside Ω U) : G u ∈ admissible Ω U ρ := by
    rw [closure_transport e he]
    change e (e.symm u.val) ∈ inside Ω U
    rw [e.apply_symm_apply]
    exact u.property
  refine ⟨G.codRestrict (admissible Ω U ρ) mem,?_⟩
  intro u
  change readField Ω ρ (e.symm u.val) = u.val
  rw [← he,e.apply_symm_apply]

theorem inside_complete (Ω U : Set (V d)) : CompleteSpace (inside Ω U) :=
  (Submodule.span ℝ (smoothCore Ω U)).isClosed_topologicalClosure.completeSpace_coe

theorem leading_operator (h : Region Ω U ρ)
    (hL : LocallyIntegrable (profile (d:=d) ρ) volume)
    (hK : HasCompactSupport (profile (d:=d) ρ)) :
    ∃ L : inside Ω U →L[ℝ] inside Ω U,
      (∀ u v, ⟪L u,v⟫ = -paired ρ u.val v.val) ∧
      (∀ u, ⟪L u,u⟫ = -energy ρ u.val) := by
  let _ := inside_complete Ω U
  obtain ⟨e,he⟩ := regular_graph Ω h.kernel h.nonneg hL hK
  obtain ⟨T,hT⟩ := lift_inside e he U
  let A := (strain Ω U ρ).comp T
  refine ⟨-(A.adjoint.comp A),?_,?_⟩
  · intro u v
    change ⟪-(A.adjoint (A u)),v⟫ = _
    rw [inner_neg_left,ContinuousLinearMap.adjoint_inner_left]
    change -⟪strain Ω U ρ (T u),strain Ω U ρ (T v)⟫ = _
    rw [h.identify,hT,hT]
  · intro u
    change ⟪-(A.adjoint (A u)),u⟫ = _
    rw [inner_neg_left,ContinuousLinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq]
    change -(‖strain Ω U ρ (T u)‖ ^ 2) = _
    rw [h.squared,hT]

theorem signed_load (Ω U : Set (V d)) {a : ℝ → ℝ} (ha : Signed d a) :
    ∃ B : H Ω →L[ℝ] inside Ω U,
      ∀ u v, ⟪B u,v⟫ = 2 * (∫ p, perturbation a v.val u p ∂both Ω) := by
  let _ := inside_complete Ω U
  obtain ⟨C,hC⟩ := ha.form Ω
  let D := (ContinuousLinearMap.precomp ℝ (inside Ω U).subtypeL).comp C
  let R := (InnerProductSpace.toDual ℝ (inside Ω U)).symm.toContinuousLinearEquiv
  refine ⟨-(R.toContinuousLinearMap.comp D),?_⟩
  intro u v
  change ⟪-((InnerProductSpace.toDual ℝ (inside Ω U)).symm (D u)),v⟫ = _
  rw [inner_neg_left,InnerProductSpace.toDual_symm_apply]
  change -(C u v.val) = _
  rw [hC,ha.symm,negativeF,neg_neg]

#print axioms leading_operator
#print axioms signed_load

end NonLocalLib.Application.P5
