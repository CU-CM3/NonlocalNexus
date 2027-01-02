module

public import NonLocalLib.Application.B2ProductTaylor
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# B2 · A normalized row in physical bond coordinates

Section 3.1, (3.8)–(3.10). Each row uses twice the one-endpoint
kernel. Its second moment is the space dimension. No uniform lower
bound on the interaction radius is needed.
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

theorem variance_identity (p : Profile E k) (a : E) :
    (∫ z : E, k ‖z‖ * ⟪a,z⟫ ^ 2) = ‖a‖ ^ 2 := by
  by_cases ha : a = 0
  · simp [ha]
  have h := norm_pos_iff.mpr ha
  let e := ‖a‖⁻¹ • a
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖a‖⁻¹),inv_mul_cancel₀ h.ne']
  calc
    _ = ‖a‖ ^ 2 * ∫ z : E, k ‖z‖ * ⟪e,z⟫ ^ 2 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      unfold e
      rw [real_inner_smul_left]
      field_simp
    _ = _ := by rw [p.diagonal e he,mul_one]

theorem covariance_identity (p : Profile E k) (a b : E) :
    (∫ z : E, k ‖z‖ * (⟪a,z⟫ * ⟪b,z⟫)) = ⟪a,b⟫ := by
  have h := variance_identity p (a+b)
  have eq (z : E) : k ‖z‖ * ⟪a + b,z⟫ ^ 2 =
      k ‖z‖ * ⟪a,z⟫ ^ 2 + k ‖z‖ * ⟪b,z⟫ ^ 2 + 2 * (k ‖z‖ * (⟪a,z⟫ * ⟪b,z⟫)) := by
    rw [inner_add_left]
    ring
  simp_rw [eq] at h
  have hs : Integrable (fun z : E => k ‖z‖ * ⟪a,z⟫ ^ 2 + k ‖z‖ * ⟪b,z⟫ ^ 2) :=
    (p.square a).add (p.square b)
  rw [integral_add hs ((p.product a b).const_mul 2),
    integral_add (p.square a) (p.square b),integral_const_mul,variance_identity p,
    variance_identity p,norm_add_sq_real] at h
  linarith

def bondRow (k : ℝ → ℝ) (u v : E → ℝ) (x z : E) := k ‖z‖ * (inc u x z * inc v x z)

theorem row_domination (p : Profile E k) (b : SmoothBound u M) (c : SmoothBound v N)
    (x z : E) : ‖bondRow k u v x z‖ ≤ 4 * M * N * (k ‖z‖ * ‖z‖ ^ 2) := by
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · have hm := b.pos
    have hn := c.pos
    have hk := p.nonneg _ (norm_nonneg z)
    rw [bondRow,Real.norm_eq_abs,abs_mul,abs_of_nonneg hk,abs_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (inc_bounds b x z hz).2.2.2
      (inc_bounds c x z hz).2.2.2 (abs_nonneg _) (by positivity)) hk).trans_eq ?_
    ring
  simp [bondRow,p.cutoff _ hz]

theorem row_finite (p : Profile E k) (b : SmoothBound u M) (c : SmoothBound v N)
    (x : E) : Integrable (bondRow k u v x) := by
  have hm := p.measurable
  have hu := b.smooth.continuous
  have hv := c.smooth.continuous
  have h : Measurable (bondRow k u v x) := by unfold bondRow inc; fun_prop
  exact (p.finite.const_mul _).mono' h.aestronglyMeasurable
    (Eventually.of_forall (row_domination p b c x))

theorem row_rate (p : Profile E k) (b : SmoothBound u M) (c : SmoothBound v N)
    {r : ℝ} (hr : r ≤ 1) (hs : ∀ s, r < s → k s = 0) (x : E) :
    |(∫ z, bondRow k u v x z) - ⟪∇ u x,∇ v x⟫| ≤
      2 * M * N * r ^ 2 * finrank ℝ E := by
  have hm := b.pos
  have hn := c.pos
  have hi := row_finite p b c x
  let Q (z : E) := k ‖z‖ * (⟪∇ u x,z⟫ * ⟪∇ v x,z⟫)
  have hp : Integrable Q := p.product _ _
  have h := Consistency.integral_bound (f:=fun z =>
      bondRow k u v x z + bondRow k u v x (-z) - 2 * Q z)
    (by positivity : 0 ≤ 4 * M * N * r ^ 2) p.finite p.normalized.le
  have hb : ∀ᵐ z : E ∂volume, |bondRow k u v x z + bondRow k u v x (-z) - 2 * Q z| ≤
      4 * M * N * r ^ 2 * (k ‖z‖ * ‖z‖ ^ 2) := by
    filter_upwards with z
    rcases le_or_gt ‖z‖ r with hz | hz
    · have hk := p.nonneg _ (norm_nonneg z)
      have ht := centered_bound b c x z (hz.trans hr)
      simp only [bondRow,Q,norm_neg,inner_gradient_left]
      rw [← mul_add,mul_left_comm 2,← mul_sub,abs_mul,abs_of_nonneg hk]
      have h₀ := mul_le_mul_of_nonneg_left ht hk
      have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2)
        (show 0 ≤ 4 * M * N * k ‖z‖ * ‖z‖ ^ 2 by positivity)
      linarith only [h₀,h₁]
    simp [bondRow,Q,hs _ hz]
  specialize h hb
  let R := LinearIsometryEquiv.neg ℝ (E:=E)
  have hj : Integrable (fun z => bondRow k u v x (-z)) :=
    (R.measurePreserving.integrable_comp_emb R.toHomeomorph.measurableEmbedding).mpr hi
  have eq : (∫ z, bondRow k u v x (-z)) = ∫ z, bondRow k u v x z :=
    R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding _
  have he : Integrable (fun z => bondRow k u v x z + bondRow k u v x (-z)) := hi.add hj
  rw [integral_sub he (hp.const_mul 2),integral_add hi hj,eq,integral_const_mul] at h
  unfold Q at h
  rw [covariance_identity p] at h
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1],by linarith only [(abs_le.mp h).2]⟩

#print axioms row_rate

end NonLocalLib.Application.B2
