module

public import NonLocalLib.Application.P5LoadOperators
import Mathlib.Analysis.Normed.Module.RieszLemma

/-!
# P5 · Zero signed mass characterizes compactness

Mengesha and Du (2014), pp. 167, 174–176. The solution map is
built from the two integral forms. We test on the L² closure of the
smooth interior fields, identified with the energy closure by the
finite-mass graph equivalence. Both operator topologies are explicit.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

variable {a : ℝ → ℝ} {D : ℝ}

def Response (Ω U : Set (V d)) (ρ a : ℝ → ℝ) (D : ℝ) : Prop :=
  ∃ K : H Ω →L[ℝ] inside Ω U,
    (∀ u v, K u = v ↔ ∀ w : inside Ω U,
      paired ρ v.val w.val = negativeF a w.val u) ∧
    (IsCompactOperator K ↔ signedMass d a D = 0) ∧
    (IsCompactOperator ((inside Ω U).subtypeL.comp K) ↔ signedMass d a D = 0)

theorem solution_criterion [NeZero d] (h : Region Ω U ρ) (hu : (interior U).Nonempty)
    (hL : LocallyIntegrable (profile (d:=d) ρ) volume)
    (hK : HasCompactSupport (profile (d:=d) ρ)) (ha : Signed d a)
    (hs : ∀ r, D ≤ r → a r = 0) (hd : ∀ x ∈ U, ∀ y, ‖y-x‖ < D → y ∈ Ω) :
    Response Ω U ρ a D := by
  let _ := inside_complete Ω U
  obtain ⟨L,hform,hdiag⟩ := leading_operator h hL hK
  obtain ⟨B,hB⟩ := signed_load Ω U ha
  obtain ⟨T,hT⟩ := leading_inverse h.domain h.measurable h.compact h.inside inside_confined
    h.kernel h.nonneg hL hK h.mass L hdiag
  let K := T.symm.toContinuousLinearMap.comp B
  have eq (u : H Ω) : L (K u) = B u := by
    rw [← hT]
    exact T.apply_symm_apply _
  have heq (u : H Ω) (v : inside Ω U) :
      K u = v ↔ ∀ w : inside Ω U, paired ρ v.val w.val = negativeF a w.val u := by
    constructor
    · rintro rfl w
      have h₁ := hform (K u) w
      rw [eq,hB] at h₁
      rw [negativeF,h₁,neg_neg]
    · intro hw
      apply T.injective
      rw [hT,hT,eq]
      apply ext_inner_right ℝ
      intro w
      rw [hB,hform,hw,negativeF,neg_neg]
  have hcrit : IsCompactOperator K ↔ signedMass d a D = 0 := by
    rw [signedMass,mul_eq_zero,or_iff_right (by norm_num : (2:ℝ) ≠ 0)]
    apply signed_mass_iff h.domain h.bounded h.measurable h.compact h.inside hu
      h.kernel h.nonneg hL hK h.mass ha.measurable ha.integrable hs hd L hdiag K
    intro u v
    rw [eq,real_inner_comm,hB]
  refine ⟨K,heq,hcrit,?_,fun hzero => (hcrit.mpr hzero).clm_comp (inside Ω U).subtypeL⟩
  intro hc
  have hproj := hc.clm_comp (inside Ω U).orthogonalProjectionOnto
  have e : (inside Ω U).orthogonalProjectionOnto ∘ ((inside Ω U).subtypeL.comp K) =
      ⇑K := funext fun u => Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K u)
  rw [e] at hproj
  exact hcrit.mp hproj

def inset (Ω : Set (V d)) (D : ℝ) := {x | D ≤ infDist x Ωᶜ}

theorem inset_geometry (Ω : Set (V d)) (hD : 0 < D) :
    IsClosed (inset Ω D) ∧ closure (inset Ω D) ⊆ Ω ∧
    ∀ x ∈ inset Ω D, ∀ y, ‖y-x‖ < D → y ∈ Ω := by
  have closed : IsClosed {x | D ≤ infDist x Ωᶜ} :=
    isClosed_le continuous_const (continuous_infDist_pt _)
  have cl : closure (inset Ω D) ⊆ {x | D ≤ infDist x Ωᶜ} :=
    closure_minimal (fun _ hx => hx) closed
  refine ⟨closed,?_,?_⟩
  · intro x hx
    by_contra hn
    have h := cl hx
    change D ≤ infDist x Ωᶜ at h
    rw [infDist_zero_of_mem (show x ∈ Ωᶜ from hn)] at h
    exact hD.not_ge h
  · intro x hx y hy
    by_contra hn
    have h := infDist_le_dist_of_mem (x:=x) (show y ∈ Ωᶜ from hn)
    rw [dist_comm,dist_eq_norm] at h
    exact hy.not_ge (le_trans hx h)

/-- The distance convention on pp. 175 and 180 retains the level set. -/
theorem inset_boundary [NeZero d] (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hD : 0 < D) :
    inset Ω D = {x ∈ Ω | D ≤ infDist x (frontier Ω)} := by
  have co : Ωᶜ.Nonempty := nonempty_compl.mpr fun he =>
    NormedSpace.unbounded_univ ℝ (V d) (he ▸ hb)
  have he (x : V d) (hx : x ∈ Ω) : infDist x Ωᶜ = infDist x (frontier Ω) := by
    obtain ⟨y,hy,hd⟩ := hΩ.isClosed_compl.exists_infDist_eq_dist co x
    have hf : y ∈ frontier Ω := by
      rw [frontier, hΩ.interior_eq]
      exact ⟨closedBall_infDist_compl_subset_closure hx (by
        rw [mem_closedBall,dist_comm,hd]),hy⟩
    refine le_antisymm (infDist_le_infDist_of_subset ?_ ⟨y,hf⟩) ?_
    · rw [frontier, hΩ.interior_eq]
      exact fun _ hz => hz.2
    · rw [hd]
      exact infDist_le_dist_of_mem hf
  ext x
  constructor
  · intro hx
    have hmem := (inset_geometry Ω hD).2.1 (subset_closure hx)
    exact ⟨hmem, (show D ≤ infDist x Ωᶜ from hx).trans_eq (he x hmem)⟩
  · rintro ⟨hx,h⟩
    exact h.trans_eq (he x hx).symm

#print axioms inset_boundary

-- claim: P5-result-6@2
/-- Theorem 3.5. On every sufficiently thin positive collar the integral
equation defines a unique bounded linear response to each L² input. Its
compactness, with either the interior or ambient L² codomain, is
equivalent to vanishing of twice the signed radial mass on the ball.
Neither the inverse nor compactness of the convolution is assumed. -/
theorem small_collar_criterion [NeZero d] (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (hm : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hL : LocallyIntegrable (profile (d:=d) ρ) volume)
    (hK : HasCompactSupport (profile (d:=d) ρ)) (hmass : PositiveMass d ρ) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, 0 < D → D < D₀ →
      ∀ a, Signed d a → (∀ r, D ≤ r → a r = 0) →
        Response Ω {x ∈ Ω | D ≤ infDist x (frontier Ω)} ρ a D := by
  obtain ⟨x,hx⟩ := hne
  have co : Ωᶜ.Nonempty := nonempty_compl.mpr fun he =>
    NormedSpace.unbounded_univ ℝ (V d) (he ▸ hb)
  have pos : 0 < infDist x Ωᶜ :=
    (infDist_pos_iff_notMem_closure co).mp (by rwa [hΩ.isClosed_compl.closure_eq,notMem_compl_iff])
  refine ⟨_,pos,?_⟩
  intro D hD hlt a ha hs
  rw [← inset_boundary hΩ hb hD]
  obtain ⟨ho,hi,hd⟩ := inset_geometry Ω hD
  have hu : (interior (inset Ω D)).Nonempty := by
    have op : IsOpen {z | D < infDist z Ωᶜ} := isOpen_lt continuous_const (continuous_infDist_pt _)
    have inc : {z | D < infDist z Ωᶜ} ⊆ inset Ω D :=
      fun z hz => (show D < infDist z Ωᶜ from hz).le
    exact ⟨x,interior_maximal inc op hlt⟩
  have hc := (hb.subset (subset_closure.trans hi)).isCompact_closure
  have h : Region Ω (inset Ω D) ρ :=
    ⟨hΩ,hb,ho.measurableSet,hc,hi,hm,hp,hL.continuous_mul (continuous_norm.pow 2),hmass⟩
  exact solution_criterion h hu hL hK ha hs hd

#print axioms small_collar_criterion

end NonLocalLib.Application.P5
