module

public import NonLocalLib.Application.B2Rows
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# B2 · The distance-capped radius and normalized endpoint kernels

Tao, Tian and Du, (3.8)–(3.11). The horizon is the minimum of a
constant cap and the distance to the complement. This equals the
distance to the boundary when the cap is inactive in the domain.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B2

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open Directional Isotropic Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E → ℝ} {M N : ℝ}
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ}

open scoped Gradient

variable {Ω : Set E} {r : E → ℝ} {q : E → ℝ → ℝ} {δ : ℝ}

def capRadius (Ω : Set E) (δ : ℝ) (x : E) := min (infDist x Ωᶜ) δ

def scaled {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℝ → ℝ) (h s : ℝ) := k (s / h) / (h ^ finrank ℝ E * h ^ 2)

theorem scaled_profile (p : Profile E k) {h : ℝ} (hh : 0 < h) (ht : h ≤ 1) :
    Profile E (scaled (E:=E) k h) := by
  let J := fun z : E => k ‖z‖ * ‖z‖ ^ 2
  have eq (z : E) : scaled (E:=E) k h ‖z‖ * ‖z‖ ^ 2 = J (h⁻¹ • z) / h ^ finrank ℝ E := by
    have hn : ‖h⁻¹ • z‖ = ‖z‖ / h := by
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hh).le,div_eq_inv_mul]
    unfold J scaled
    rw [hn]
    field_simp
  refine ⟨(p.measurable.comp (measurable_id.div_const _)).div_const _,
    fun s hs => div_nonneg (p.nonneg _ (div_nonneg hs hh.le)) (by positivity),?_,?_,?_⟩
  · intro s hs
    rw [scaled,p.cutoff _ (by rw [lt_div_iff₀ hh,one_mul]; exact ht.trans_lt hs),zero_div]
  · simp_rw [eq]
    exact (p.finite.comp_smul (inv_ne_zero hh.ne')).div_const _
  simp_rw [eq]
  rw [integral_div,Measure.integral_comp_inv_smul_of_nonneg volume J hh.le,smul_eq_mul,
    mul_comm,mul_div_cancel_right₀ _ (by positivity)]
  exact p.normalized

omit [MeasurableSpace E] [BorelSpace E] in
theorem cap_boundary [Nontrivial E] (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {x : E} (hx : x ∈ Ω) (δ : ℝ) :
    capRadius Ω δ x = min (infDist x (frontier Ω)) δ := by
  have co : Ωᶜ.Nonempty := nonempty_compl.mpr fun he =>
    NormedSpace.unbounded_univ ℝ E (he ▸ hb)
  obtain ⟨y,hy,hd⟩ := ho.isClosed_compl.exists_infDist_eq_dist co x
  have hf : y ∈ frontier Ω := by
    rw [frontier, ho.interior_eq]
    exact ⟨closedBall_infDist_compl_subset_closure hx (by
      rw [mem_closedBall,dist_comm,hd]),hy⟩
  unfold capRadius
  congr 1
  refine le_antisymm (infDist_le_infDist_of_subset ?_ ⟨y,hf⟩) ?_
  · rw [frontier, ho.interior_eq]
    exact fun _ hz => hz.2
  · rw [hd]
    exact infDist_le_dist_of_mem hf

theorem capped_rows [Nontrivial E] (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (p : Profile E k) (hs : ∀ s, 1 ≤ s → k s = 0) (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    Rows Ω (capRadius Ω δ) (fun x => scaled (E:=E) k (capRadius Ω δ x)) δ := by
  have co : Ωᶜ.Nonempty := nonempty_compl.mpr fun he =>
    NormedSpace.unbounded_univ ℝ E (he ▸ hb)
  have hp (x : E) (hx : x ∈ Ω) : 0 < capRadius Ω δ x :=
    lt_min ((infDist_pos_iff_notMem_closure co).mp
      (by rwa [ho.isClosed_compl.closure_eq,notMem_compl_iff])) hδ
  refine ⟨ho,hb,h₁,?_,fun x hx => ⟨hp x hx,min_le_right _ _,min_le_left _ _⟩,
    fun x hx => scaled_profile p (hp x hx) ((min_le_right _ _).trans h₁),?_⟩
  · have mk := p.measurable
    have hc : Continuous (capRadius Ω δ) := (continuous_infDist_pt _).min continuous_const
    unfold Function.uncurry scaled
    fun_prop
  intro x hx s h
  rw [scaled,hs _ (by rwa [le_div_iff₀ (hp x hx),one_mul]),zero_div]

#print axioms cap_boundary
#print axioms capped_rows

end NonLocalLib.Application.B2
