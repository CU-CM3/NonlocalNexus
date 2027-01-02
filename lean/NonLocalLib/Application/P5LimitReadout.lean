module

public import NonLocalLib.Application.P5ScaledRow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · A continuous weak Navier test on the bounded region

The Hessian and the Laplacian are bounded on the closure. A single constant controls the distributional response to a varying displacement.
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

open Laplacian

def localAction (v : V d → ℝ) (a x e : V d) :=
  -(navierEntry v x e a / ((d:ℝ) * ((d:ℝ)+2)))

theorem local_sub (v : V d → ℝ) (a x e h : V d) :
    localAction v a x e - localAction v a x h = localAction v a x (e-h) := by
  have apply_sub (A B : V d →L[ℝ] ℝ) : (A-B) a = A a-B a := rfl
  simp only [localAction,navierEntry,inner_sub_left,map_sub,apply_sub]
  ring

theorem displacement_l1 [IsFiniteMeasure (fieldMeasure Ω)] (u : H Ω) :
    (∫ x, ‖u x‖ ∂fieldMeasure Ω) ≤ (1 + (fieldMeasure Ω).real univ) * ‖u‖ := by
  by_cases hz : u = 0
  · rw [hz,norm_zero,mul_zero]
    apply le_of_eq
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero (V d) 2 (fieldMeasure Ω)] with x hx
    rw [hx,Pi.zero_apply,norm_zero]
    rfl
  have hs := (Lp.memLp u).integrable (by norm_num)
  have ht := (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  have hm := integral_mono (hs.norm.const_mul ‖u‖) (ht.add (integrable_const (‖u‖^2)))
    (fun x => by
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖u‖-‖u x‖),sq_nonneg ‖u‖,sq_nonneg ‖u x‖])
  rw [integral_const_mul,integral_add' ht (integrable_const _),integral_norm_sq,
    integral_const,smul_eq_mul] at hm
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  linarith only [hm]

theorem local_bound (hb : Bornology.IsBounded Ω) (b : Bounds v M) (a : V d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ω, ∀ e, |localAction v a x e| ≤ C * ‖e‖ := by
  have hd : Continuous (fderiv ℝ (fderiv ℝ v)) :=
    (b.smooth.fderiv_right (m:=2) (by norm_num)).continuous_fderiv (by norm_num)
  obtain ⟨U,hU⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
    (continuous_laplacian b).continuousOn
  obtain ⟨K,hK⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
    (f:=fderiv ℝ (fderiv ℝ v)) hd.continuousOn
  refine ⟨(‖a‖ * |U| + 2 * |K| * ‖a‖) / |(d:ℝ)*((d:ℝ)+2)|,by positivity,?_⟩
  intro x hx e
  let A := fderiv ℝ (fderiv ℝ v) x
  have m (p q : V d) : |A p q| ≤ |K| * ‖p‖ * ‖q‖ := by
    rw [← Real.norm_eq_abs]
    exact ((A p).le_opNorm q).trans (mul_le_mul_of_nonneg_right
      ((A.le_opNorm p).trans (mul_le_mul_of_nonneg_right
        ((hK x (subset_closure hx)).trans (le_abs_self _)) (norm_nonneg _))) (norm_nonneg _))
  rw [localAction,abs_neg,abs_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  unfold navierEntry
  have h₀ : |⟪e,a⟫ * Δ v x| ≤ ‖e‖ * ‖a‖ * |U| := by
    rw [abs_mul,← Real.norm_eq_abs (Δ v x)]
    exact mul_le_mul (abs_real_inner_le_norm _ _) ((hU _ (subset_closure hx)).trans
      (le_abs_self _)) (norm_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add h₀ (m e a))) (m a e)).trans_eq ?_)
  ring

theorem local_int [IsFiniteMeasure (fieldMeasure Ω)] (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (b : Bounds v M) (a : V d) (u : H Ω) :
    Integrable (fun x => localAction v a x (u x)) (fieldMeasure Ω) := by
  obtain ⟨C,_,hc⟩ := local_bound hb b a
  refine (((Lp.memLp u).integrable (by norm_num)).norm.const_mul C).mono' ?_ ?_
  · have hd : Continuous (fderiv ℝ (fderiv ℝ v)) :=
      (b.smooth.fderiv_right (m:=2) (by norm_num)).continuous_fderiv (by norm_num)
    have hu := (Lp.stronglyMeasurable u).measurable
    have hl := (continuous_laplacian b).measurable
    unfold localAction navierEntry
    apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  rw [Real.norm_eq_abs]
  exact hc _ hx _

#print axioms local_bound
#print axioms displacement_l1

end NonLocalLib.Application.P5.LocalLimit
