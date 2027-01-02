module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing a constant mode on a closed space

The ambient norm can itself be a graph norm. No closedness in the
weaker topology of the first graph coordinate is used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Core
open Metric Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem constant_separation (V : Submodule ℝ X) (hc : IsClosed (V : Set X))
    (e : X) (he : e ∉ V) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ V, ∀ a : ℝ, ‖u‖ ≤ K * ‖u - a • e‖ := by
  obtain ⟨ε,hε,hball⟩ := isOpen_iff.mp hc.isOpen_compl e he
  refine ⟨1 + ‖e‖ / ε,by positivity,?_⟩
  intro u hu a
  have ha : ε * |a| ≤ ‖u - a • e‖ := by
    by_cases h : a = 0
    · simp [h]
    have hfar : ε ≤ ‖a⁻¹ • u - e‖ := by
      by_contra! ht
      exact (hball (mem_ball_iff_norm.mpr ht)) (V.smul_mem a⁻¹ hu)
    have hd := mul_le_mul_of_nonneg_left hfar (abs_nonneg a)
    rw [← Real.norm_eq_abs,← norm_smul,smul_sub,smul_inv_smul₀ h,mul_comm] at hd
    simpa only [Real.norm_eq_abs] using hd
  have ht : ‖a • e‖ ≤ ‖e‖ / ε * ‖u - a • e‖ := by
    rw [norm_smul,Real.norm_eq_abs,div_mul_eq_mul_div,le_div_iff₀ hε]
    linarith only [mul_le_mul_of_nonneg_left ha (norm_nonneg e)]
  rw [add_mul,one_mul]
  exact (norm_le_norm_sub_add u (a • e)).trans (add_le_add le_rfl ht)

#print axioms constant_separation

end NonLocalLib.Core
