module

public import NonLocalLib.Application.P13

/-!
# P13 · Isotropy before irreversible damage

Silling and Askari (2005), pp. 1527–1528, (5), (11) and (17). A
material isometry acts on the reference vector and a spatial isometry
acts on the current vector. They need not be the same. No invariance
under a change of fracture history is imposed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P13

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open BondModel BondHistory

/-- Relative displacement expressed through current and reference bonds. -/
theorem central_current (f : ℝ → ℝ) (y ξ : E) :
    central f (y - ξ) ξ = f ((‖y‖ - ‖ξ‖) / ‖ξ‖) • (‖y‖⁻¹ • y) := by
  simp only [central,strain,sub_add_cancel,axis]

-- claim: P13-result-2@2
/-- Stretch is positive exactly in extension for a nonzero reference
bond. Equal stretches give equal scalar responses. Material isometries
at fixed current separation do not affect the force, while spatial
isometries rotate it. Reversing the oriented pair negates the force. -/
theorem stretch_law (f : ℝ → ℝ) (ξ y : E) (hξ : ξ ≠ 0) :
    strain (y - ξ) ξ = (‖y‖ - ‖ξ‖) / ‖ξ‖ ∧
    (0 < strain (y - ξ) ξ ↔ ‖ξ‖ < ‖y‖) ∧
    central f (y - ξ) ξ = f ((‖y‖ - ‖ξ‖) / ‖ξ‖) • (‖y‖⁻¹ • y) ∧
    (∀ ξ' y' : E, ‖ξ'‖ = ‖ξ‖ → ‖y'‖ = ‖y‖ →
      f (strain (y' - ξ') ξ') = f (strain (y - ξ) ξ)) ∧
    (∀ Q R : E ≃ₗᵢ[ℝ] E,
      strain (R y - Q ξ) (Q ξ) = strain (y - ξ) ξ ∧
      central f (R y - Q ξ) (Q ξ) = R (central f (y - ξ) ξ)) ∧
    central f (-(y - ξ)) (-ξ) = -central f (y - ξ) ξ := by
  have hn := norm_pos_iff.mpr hξ
  refine ⟨by simp [strain],?_,central_current f y ξ,?_,?_,central_skew _ _ _⟩
  · rw [strain,sub_add_cancel,lt_div_iff₀ hn,zero_mul,sub_pos]
  · intro ξ' y' h₁ h₂
    simp only [strain,sub_add_cancel,h₁,h₂]
  · intro Q R
    simp only [strain,sub_add_cancel,LinearIsometryEquiv.norm_map,
      central_current,map_smul]
    simp

#print axioms stretch_law

end NonLocalLib.Application.P13
