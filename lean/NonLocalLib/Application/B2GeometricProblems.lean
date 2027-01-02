module

public import NonLocalLib.Application.B2DriftEstimate
public import NonLocalLib.Core.ConstantSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B2 · Four variational boundary problems on a variable horizon

The measure comparison implies (3.12) for the normalized Neumann
space. A graph-closed space inherits that inequality precisely when
it excludes the unit state. This applies to the Dirichlet graph closure
without declaring that closure to be closed in the weaker L² topology.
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

variable [IsFiniteMeasure (reg Ω)] {ν : Measure E} [IsProbabilityMeasure ν]
  {π : Measure (E × E)}

theorem gap_transfer (hp : 0 < volume.real Ω) (h : Gap (mass Ω q).ker)
    (V : Submodule ℝ (State Ω q)) (hc : IsClosed (V : Set (State Ω q))) :
    Gap V ↔ unitState Ω q ∉ V := by
  have hz : G Ω q (unitState Ω q) = 0 := rfl
  constructor
  · rintro ⟨C,_,hC⟩ hu
    have hn := hC _ hu
    rw [hz,norm_zero] at hn
    have he : unitState Ω q = 0 := by
      apply norm_eq_zero.mp
      have hb := split_norm (unitState Ω q)
      rw [hz,norm_zero] at hb
      nlinarith only [hb,hn,sq_nonneg ‖unitState Ω q‖]
    have hr := mass_unit (Ω:=Ω) q
    rw [he,map_zero] at hr
    exact hp.ne hr
  intro he
  obtain ⟨K,hK,hb⟩ := constant_separation V hc _ he
  obtain ⟨C,hC,hl⟩ := h
  refine ⟨K^2*(C+1),by positivity,?_⟩
  intro u hu
  let t := mass Ω q u / volume.real Ω
  let w := u - t • unitState Ω q
  have hm : w ∈ (mass Ω q).ker := by
    change mass Ω q (u - t • unitState Ω q) = 0
    rw [map_sub,map_smul,smul_eq_mul,mass_unit,div_mul_cancel₀ _ hp.ne',sub_self]
  have hw : G Ω q w = G Ω q u := by
    rw [show w = u - t • unitState Ω q from rfl,map_sub,map_smul,hz,smul_zero,sub_zero]
  have hv : ‖w‖ ^ 2 ≤ (C+1)*‖G Ω q u‖ ^ 2 := by
    have hle := hl w hm
    rw [hw] at hle
    rw [split_norm w,hw]
    linarith only [hle]
  calc
    _ ≤ ‖u‖ ^ 2 := by rw [split_norm u]; exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ (K * ‖w‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (hb u hu t) 2
    _ = K^2 * ‖w‖^2 := mul_pow _ _ _
    _ ≤ K^2 * ((C+1)*‖G Ω q u‖^2) := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

-- claim: B2-result-1@3
/-- A flow criterion for (3.12), lifted and zero Dirichlet data, shifted
and zero Neumann data, and the unnormalized Neumann compatibility law.
The Dirichlet alternative is conditional only on exclusion of constants
from the graph closure. The theorem also characterizes that exclusion. -/
theorem four_problems (h : Rows Ω r q δ) (hp : 0 < volume.real Ω)
    (d : Coupling.Drift (reg Ω) ν π (bonds Ω q)) :
    Gap (mass Ω q).ker ∧
    (∀ V : Submodule ℝ (State Ω q), IsClosed (V : Set (State Ω q)) →
      (Gap V ↔ unitState Ω q ∉ V)) ∧
    (unitState Ω q ∉ variationD Ω q ↔
      ∀ (g : State Ω q) (F : StrongDual ℝ (State Ω q)), ∃! u,
        u - g ∈ variationD Ω q ∧
        ∀ v ∈ variationD Ω q, form Ω q (J Ω q u) (J Ω q v) = F v) ∧
    (∀ (a : State Ω q) (F : StrongDual ℝ (State Ω q)), ∃! u,
      (∫ x in Ω, J Ω q (u-a) x) = 0 ∧ ∀ v, (∫ x in Ω, J Ω q v x) = 0 →
      form Ω q (J Ω q u) (J Ω q v) = F v + form Ω q (J Ω q a) (J Ω q v)) ∧
    ∀ F : StrongDual ℝ (State Ω q),
      (∃! u, (∫ x in Ω, J Ω q u x) = 0 ∧ (∀ v, form Ω q (J Ω q u) (J Ω q v) = F v) ∧
        ∀ w, (∀ v, form Ω q (J Ω q w) (J Ω q v) = F v) ↔
          ∃ t : ℝ, w = u + t • unitState Ω q) ↔ F (unitState Ω q) = 0 := by
  have hn : Gap (mass Ω q).ker := ⟨d.constant,d.nonneg,mean_poincare h d⟩
  refine ⟨hn,gap_transfer hp hn,⟨fun hu => dirichlet_lift h
    ((gap_transfer hp hn _ (Submodule.isClosed_topologicalClosure _)).mpr hu),?_⟩,
    neumann_shift h hn,compatible h hp hn⟩
  intro hsol hu
  have hh := hsol 0 0
  have he : unitState Ω q = 0 := by
    apply hh.unique
    · refine ⟨by simpa only [sub_zero] using hu,fun v _ => ?_⟩
      rw [← h.weak]
      exact (no_unit_force v).2
    · refine ⟨by simp,fun v _ => ?_⟩
      rw [← h.weak,map_zero]
  have hr := mass_unit (Ω:=Ω) q
  rw [he,map_zero] at hr
  exact hp.ne hr

#print axioms gap_transfer
#print axioms four_problems

end NonLocalLib.Application.B2
