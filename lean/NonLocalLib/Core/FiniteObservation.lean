module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Density with exact finite dimensional observations. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Core.FiniteObservation
open Set Filter Topology

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]

/-- Exact interpolation costs only a fixed factor in the approximation
error. There is no independence assumption on the observations. -/
theorem correction (T : E →ₗ[𝕜] F) (A : F →L[𝕜] G) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ closure (range T), ∀ u : E,
      ∃ v : E, A (T v) = A x ∧ ‖T v - x‖ ≤ C * ‖T u - x‖ := by
  let L := A.toLinearMap.comp T
  obtain ⟨B,hB⟩ := LinearMap.exists_rightInverse_of_surjective L.rangeRestrict
    (LinearMap.range_rangeRestrict L)
  let P := (T.comp B).toContinuousLinearMap
  refine ⟨1+‖P‖*‖A‖,by positivity,?_⟩
  intro x hx u
  have h₀ : A x ∈ LinearMap.range L := by
    have hc : IsClosed (LinearMap.range L : Set G) := Submodule.isClosed_of_finiteDimensional _
    exact (closure_minimal (t:=A ⁻¹' (LinearMap.range L : Set G))
      (by rintro _ ⟨z,rfl⟩; exact ⟨z,rfl⟩) (hc.preimage A.continuous)) hx
  let d : LinearMap.range L := ⟨A (T u - x),by
    rw [map_sub]
    exact (LinearMap.range L).sub_mem ⟨u,rfl⟩ h₀⟩
  have hb : A (T (B d)) = A (T u-x) := by
    change (L.rangeRestrict (B d) : G) = (d : G)
    exact congrArg Subtype.val (LinearMap.congr_fun hB d)
  refine ⟨u-B d,by rw [map_sub,map_sub,hb,map_sub,sub_sub_cancel],?_⟩
  rw [map_sub,sub_right_comm,add_mul,one_mul,mul_assoc]
  apply (norm_sub_le _ _).trans
  apply add_le_add le_rfl
  exact (P.le_opNorm d).trans (mul_le_mul_of_nonneg_left (A.le_opNorm (T u-x)) (norm_nonneg _))

theorem interpolate (T : E →ₗ[𝕜] F) (A : F →L[𝕜] G)
    {x : F} (hx : x ∈ closure (range T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E, A (T v) = A x ∧ ‖T v - x‖ < ε := by
  obtain ⟨C,hC,h⟩ := correction T A
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := Metric.mem_closure_iff.mp hx _ (div_pos hε hC)
  rw [dist_comm,dist_eq_norm,lt_div_iff₀' hC] at hu
  obtain ⟨v,he,hv⟩ := h x hx u
  exact ⟨v,he,hv.trans_lt hu⟩

#print axioms correction
#print axioms interpolate

end NonLocalLib.Core.FiniteObservation
