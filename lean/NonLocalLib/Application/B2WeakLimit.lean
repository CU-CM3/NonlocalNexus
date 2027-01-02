module

public import NonLocalLib.Application.B2Symmetrization
public import NonLocalLib.Application.B2CappedRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B2 · The limit of the symmetric weak form

Section 3.2, p. 1058. The local density is the inner product of the two gradients. The constants are uniform even for rows very close to the interface.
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

open InnerProductSpace

def localDensity (u v : E → ℝ) (x : E) := ⟪∇ u x,∇ v x⟫

omit [MeasurableSpace E] [BorelSpace E] in
theorem gradient_continuous (b : SmoothBound u M) : Continuous (∇ u) :=
  (toDual ℝ E).symm.continuous.comp (b.smooth.continuous_fderiv (by norm_num))

theorem Rows.local_integral (h : Rows Ω r q δ) (b : SmoothBound u M) (c : SmoothBound v N) :
    Integrable (localDensity u v) (reg Ω) := by
  let _ := h.finite
  have hc : Continuous (localDensity u v) :=
    (gradient_continuous b).inner (gradient_continuous c)
  apply (integrable_const (M*N)).mono' hc.aestronglyMeasurable
  filter_upwards with x
  rw [localDensity]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [← (toDual ℝ E).norm_map (∇ u x),← (toDual ℝ E).norm_map (∇ v x),
    toDual_gradient,toDual_gradient]
  exact mul_le_mul (b.first _) (c.first _) (norm_nonneg _) b.pos

theorem Rows.form_rate (h : Rows Ω r q δ) (b : SmoothBound u M) (c : SmoothBound v N) :
    |form Ω q u v - ∫ x in Ω, localDensity u v x| ≤
      volume.real Ω * (2 * M * N * δ ^ 2 * finrank ℝ E) := by
  let _ := h.finite
  have hm := b.pos
  have hn := c.pos
  have hi : Integrable (fun x => ∫ y in Ω, single q u v x y) (volume.restrict Ω) :=
    (h.product b c).integral_prod_left
  rw [(h.symmetric b c).2,← integral_sub hi (h.local_integral b c),← Real.norm_eq_abs]
  have hi' : Integrable (fun _ : E => (2 * M * N * δ ^ 2 * finrank ℝ E)) (volume.restrict Ω) :=
    integrable_const _
  refine (norm_integral_le_of_norm_le hi' ?_).trans_eq (setIntegral_const _)
  filter_upwards [ae_restrict_mem (μ:=volume) h.domain.measurableSet] with x hx
  rw [Real.norm_eq_abs]
  exact (h.profile_rate b c hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (h.radius x hx).1.le (h.radius x hx).2.1 2) (by positivity))
      (Nat.cast_nonneg _))

def capped (Ω : Set E) (k : ℝ → ℝ) (δ : ℝ) (x : E) :=
  scaled (E:=E) k (capRadius Ω δ x)

-- claim: B2-result-2@2
/-- The distance-capped horizon of (3.11), the normalized two-point
kernel in (3.8)–(3.9), and the smooth-test calculation on p. 1058.
After symmetrizing the integral, the single-endpoint error is quadratic
in the distance cap. The full weak form has a quadratic global bound.
No convergence of solutions follows merely from this estimate. -/
theorem heterogeneous_limit [Nontrivial E] (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (p : Profile E k) (hs : ∀ s, 1 ≤ s → k s = 0)
    (hu : ContDiff ℝ ∞ u) (su : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (sv : HasCompactSupport v) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      let q := capped Ω k δ
      Rows Ω (capRadius Ω δ) q δ ∧
      Integrable (density q u v) ((reg Ω).prod (reg Ω)) ∧
      form Ω q u v = (∫ x in Ω, ∫ y in Ω, single q u v x y) ∧
      (∀ x ∈ Ω, capRadius Ω δ x = min (infDist x (frontier Ω)) δ ∧
        (∫ y in Ω, q x ‖y-x‖ / 2 * ‖y-x‖ ^ 2) = (finrank ℝ E:ℝ) / 2 ∧
        |(∫ y in Ω, single q u v x y) - localDensity u v x| ≤ C * capRadius Ω δ x ^ 2) ∧
      |form Ω q u v - ∫ x in Ω, localDensity u v x| ≤ volume.real Ω * (C * δ ^ 2)) ∧
    Tendsto (fun δ => form Ω (capped Ω k δ) u v) (𝓝[>] 0)
      (𝓝 (∫ x in Ω, localDensity u v x)) := by
  obtain ⟨M,b⟩ := smooth_bound hu su
  obtain ⟨N,c⟩ := smooth_bound hv sv
  have hm := b.pos
  have hn := c.pos
  let C := 2 * M * N * (finrank ℝ E:ℝ)
  have bound (δ : ℝ) (hd : 0 < δ) (ht : δ ≤ 1) :
      |form Ω (capped Ω k δ) u v - ∫ x in Ω, localDensity u v x| ≤
      volume.real Ω * (C * δ ^ 2) := by
    have h := capped_rows ho hb p hs hd ht
    exact (h.form_rate b c).trans_eq (by unfold C; ring)
  refine ⟨⟨C,by unfold C; positivity,?_⟩,?_⟩
  · intro δ hd ht
    have h := capped_rows ho hb p hs hd ht
    obtain ⟨hi,he⟩ := h.symmetric b c
    refine ⟨h,hi,he,?_,bound δ hd ht⟩
    intro x hx
    exact ⟨cap_boundary ho hb hx δ,h.normalized hx,
      (h.profile_rate b c hx).trans_eq (by unfold C; ring)⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun δ => volume.real Ω * (C * δ ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((ht.pow 2).const_mul C).const_mul (volume.real Ω)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  · filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds] with δ hd h₁
    rw [Real.norm_eq_abs]
    exact bound δ hd h₁.le

#print axioms heterogeneous_limit

end NonLocalLib.Application.B2
