module

public import NonLocalLib.Application.F5MeasureLimits
import Mathlib.Tactic.NormNum

/-!
# Which representatives are cones?

Caffarelli, Roquejoffre and Savin, arXiv:0905.1183v1, §4 and Theorem 9.2.
The convention on the two measure interiors leaves the interface undecided.
We characterize precisely the remaining pointwise choice.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s : ℝ} {E D F : Set (Space n)} {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

/-- The two inclusions imposed at the beginning of §4. -/
def respectsPhases (D : Set X) : Prop :=
  openPhase D ⊆ D ∧ D ⊆ phase D

theorem split_representative (h : respectsPhases D) (x : X) :
    x ∈ D ↔ x ∈ openPhase D ∨ (x ∈ D ∧ x ∈ edge D) := by
  refine ⟨fun hx => ?_,fun h' => h'.elim (fun h₁ => h.1 h₁) And.left⟩
  by_cases hi : x ∈ openPhase D
  · exact Or.inl hi
  have hc : x ∈ phase Dᶜ := not_not.mp hi
  exact Or.inr ⟨hx,phase_edge D ⟨h.2 hx,hc⟩⟩

theorem cone.ray_iff (h : cone E) (x : X) {t : ℝ} (ht : 0 < t) :
    t • x ∈ E ↔ x ∈ E := by
  have hh := smul_mem_smul_set_iff₀ ht.ne' E x
  rw [h t ht] at hh
  exact hh

theorem cone.boundary (h : cone E) : cone (edge E) := by
  intro t ht
  rw [← edge_dilate ht,h t ht]

theorem cone_iff_radial_choice (hr : respectsPhases D)
    (ha : D =ᵐ[vol] openPhase D) (hc : cone (openPhase D)) :
    cone D ↔ ∀ x ∈ edge D, ∀ t : ℝ, 0 < t → (t • x ∈ D ↔ x ∈ D) := by
  refine ⟨fun h x _ _ ht => h.ray_iff x ht, ?_⟩
  intro rad
  have he : cone (edge D) := by rw [edge_common ha]; exact hc.boundary
  intro t ht
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  have hi := inv_pos.mpr ht
  by_cases hx : x ∈ edge D
  · exact rad x hx _ hi
  have hx' := (he.ray_iff x hi).not.mpr hx
  rw [split_representative hr _,split_representative hr x, hc.ray_iff x hi]
  simp only [hx',hx,and_false,or_false]

-- claim: F5-t9-2@2
/-- For every specified local L¹ blow-up limit the open representative is
a minimal cone. For a representative allowed by §4, equality of sets
under every dilation holds exactly when the boundary choices follow rays. -/
theorem minimal_radial_limit [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : NullMeasurableSet E vol) (hm : minimizesIn s (ball 0 1) E)
    (hv : (0:X) ∈ edge E) (hd : NullMeasurableSet D vol)
    (ht : Tendsto seq atTop atTop) (hl : localL1 (fun i => seq i • E) D) :
    minimalClass s D ∧ (∀ t > (0:ℝ), t • D =ᵐ[vol] D) ∧
    D =ᵐ[vol] openPhase D ∧ IsOpen (openPhase D) ∧ minimalClass s (openPhase D) ∧
    (0:X) ∈ edge (openPhase D) ∧ cone (openPhase D) ∧ cone (edge D) ∧
    (respectsPhases D →
      (cone D ↔ ∀ x ∈ edge D, ∀ t : ℝ, 0 < t → (t • x ∈ D ↔ x ∈ D))) := by
  obtain ⟨hmin,ha,hrep,ho,hm',hz,hc⟩ := theorem92 hs hs' he hm hv hd ht hl
  refine ⟨hmin,ha,hrep,ho,hm',hz,hc,?_,fun hr => cone_iff_radial_choice hr hrep hc⟩
  rw [edge_common hrep]
  exact hc.boundary

-- claim: F5-t9-2@2
/-- Whenever the limiting interface has a nonzero point, adjoining just
that point to the open representative preserves both §4 inclusions,
minimality and the L¹ limit, but destroys invariance under doubling. -/
theorem exceptional_choice [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : NullMeasurableSet E vol) (hm : minimizesIn s (ball 0 1) E)
    (hv : (0:X) ∈ edge E) (hd : NullMeasurableSet D vol)
    (ht : Tendsto seq atTop atTop) (hl : localL1 (fun i => seq i • E) D)
    (x : X) (hx : x ∈ edge D) (hne : x ≠ 0) :
    let F := insert x (openPhase D)
    D =ᵐ[vol] F ∧ respectsPhases F ∧ minimalClass s F ∧
      localL1 (fun i => seq i • E) F ∧ (2:ℝ) • F ≠ F := by
  obtain ⟨hmin,_,ha,ho,_,_,hc⟩ := theorem92 hs hs' he hm hv hd ht hl
  let U := openPhase D
  let F := insert x U
  have haf : U =ᵐ[vol] F := by
    filter_upwards [show ∀ᵐ y ∂vol, y ≠ x by simp [ae_iff]] with y hy
    change y ∈ U ↔ y ∈ insert x U
    simp only [mem_insert_iff,hy,false_or]
  have hdf := ha.trans haf
  have hfix : openPhase F = U := (openPhase_congr hdf).symm
  have heq : phase F = phase D := by
    unfold phase
    rw [Measure.restrict_congr_set hdf]
  have hp : x ∈ phase D := ball_phase.mpr fun r hr => (hx r hr).1
  have hn : x ∉ U := fun h => h (ball_phase.mpr fun r hr => (hx r hr).2)
  refine ⟨hdf,⟨?_,?_⟩,hmin.congr_set hd hdf,convergence_eq (show E =ᵐ[vol] E from ae_of_all _ fun _ => Iff.rfl) hdf ht hl,?_⟩
  · rw [hfix]
    exact subset_insert _ _
  · rw [heq]
    have hpu : phase D = phase U := by unfold phase; rw [Measure.restrict_congr_set ha]
    refine insert_subset hp ?_
    rw [hpu]
    intro y hy
    have hcover : y ∈ phase U ∪ phase Uᶜ := by rw [phases_cover ho.measurableSet]; trivial
    exact hcover.resolve_right (show y ∈ openPhase U by
      rw [← openPhase_congr ha]; exact hy)
  intro hh
  change (2:ℝ) • F = F at hh
  have hh' : (2:ℝ) • x ∈ F := by
    have hmem : (2:ℝ) • x ∈ (2:ℝ) • F := smul_mem_smul_set (mem_insert x U)
    rwa [hh] at hmem
  rcases hh' with hdbl | hdbl
  · exact hne (by simpa [two_smul] using hdbl)
  exact hn ((hc.ray_iff x (by norm_num : (0:ℝ) < 2)).mp hdbl)

#print axioms minimal_radial_limit
#print axioms exceptional_choice

end NonLocalLib.Application.F5.Reduction
