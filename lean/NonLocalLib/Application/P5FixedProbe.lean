module

public import NonLocalLib.Application.P5TestRows
public import NonLocalLib.Application.P5SmoothLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · Admissibility of every fixed compact interior test

A positive thickness follows from compact support. The test enters the actual graph closure once the horizon is below that margin.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5.LocalLimit

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open JumpSpace Probe BondHistory RadialMoment Horizon Isotropic NonLocalLib.Core.Directional
open scoped ContDiff
variable {d : ℕ} {Ω U : Set (V d)} {ρ g F : ℝ → ℝ} {δ D M t : ℝ}
    {f : V d → V d} {v : V d → ℝ} {a : V d} {u w : H Ω}

theorem interior_test [NeZero d] (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hk : HasCompactSupport v) (hi : tsupport v ⊆ Ω) :
    ∃ D > 0, ∀ δ, 0 < δ → δ < D → Window Ω δ v ∧ tsupport v ⊆ inset Ω δ := by
  obtain ⟨D,hD,hd⟩ := hk.exists_thickening_subset_open hΩ hi
  have co : Ωᶜ.Nonempty := nonempty_compl.mpr fun he =>
    NormedSpace.unbounded_univ ℝ (V d) (he ▸ hb)
  refine ⟨D,hD,fun δ _ hδ => ⟨?_,?_⟩⟩
  · intro x hx y hy
    exact hd (mem_thickening_iff.mpr ⟨x,subset_tsupport v hx,
      by rw [dist_eq_norm]; exact hy.trans_lt hδ⟩)
  intro x hx
  apply (le_infDist co).mpr
  intro y hy
  exact le_of_not_gt fun h => hy (hd (mem_thickening_iff.mpr
    ⟨x,hx,by rw [dist_comm]; exact h.trans hδ⟩))

theorem test_lift (reg : Region Ω U ρ)
    (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (hi : tsupport v ⊆ U)
    (a : V d) :
    ∃ z : State Ω U ρ, (J Ω U ρ z : V d → V d) =ᵐ[fieldMeasure Ω] fun x => v x • a := by
  let p : V d → V d := fun x => v x • a
  have hc : ContDiff ℝ ∞ p := hv.smul contDiff_const
  have hs : tsupport p ⊆ tsupport v := by
    apply closure_mono
    intro x hx h
    exact hx (by simp [p,h])
  have ht : HasCompactSupport p := IsCompact.of_isClosed_subset hk (isClosed_tsupport _) hs
  have hm := hc.continuous.memLp_of_hasCompactSupport (μ:=fieldMeasure Ω) (p:=2) ht
  obtain ⟨z,hz⟩ := reg.lift_test (u:=hm.toLp p)
    ⟨p,hc,ht,hs.trans hi,hm.coeFn_toLp⟩
  refine ⟨z,?_⟩
  change (disp Ω U ρ z : V d → V d) =ᵐ[fieldMeasure Ω] p
  rw [hz]
  exact hm.coeFn_toLp

theorem region_horizon [NeZero d] (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : Density d g) (hpos : ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, 0 < g r)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    Region Ω (inset Ω δ) (leading d g δ) := by
  obtain ⟨hm,hp,hi,_⟩ := unit_moment hg hδ h₁
  obtain ⟨ho,hs,_⟩ := inset_geometry Ω hδ
  refine ⟨hΩ,hb,ho.measurableSet,hb.isCompact_closure.of_isClosed_subset isClosed_closure (hs.trans subset_closure),hs,hm,hp,hi.locallyIntegrable,?_⟩
  obtain ⟨r₀,h₀,hg'⟩ := hpos
  intro D hD
  let B := {z : V d | ‖z‖ ∈ Ioo 0 (min D (r₀*δ))}
  have hB : IsOpen B := isOpen_Ioo.preimage continuous_norm
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hD (mul_pos h₀ hδ))
  obtain ⟨z,hz⟩ := exists_norm_eq (V d) hr.le
  have hne : B.Nonempty := ⟨z,show ‖z‖ ∈ Ioo 0 (min D (r₀*δ)) from hz.symm ▸ ⟨hr,hr'⟩⟩
  refine lt_of_lt_of_le (hB.measure_pos volume hne) (measure_mono ?_)
  rintro y ⟨hy,hy'⟩
  have he := hg' (‖y‖/δ) ⟨div_pos hy hδ,(div_lt_iff₀ hδ).mpr (lt_min_iff.mp hy').2⟩
  exact ⟨hy,(lt_min_iff.mp hy').1,div_pos (div_pos he (pow_pos hδ _)) (sq_pos_of_pos hy)⟩

#print axioms region_horizon
#print axioms test_lift

end NonLocalLib.Application.P5.LocalLimit
