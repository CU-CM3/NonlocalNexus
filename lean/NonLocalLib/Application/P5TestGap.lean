module

public import NonLocalLib.Application.P5WeakProbe
public import NonLocalLib.Application.P5LimitReadout
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · Consistency tested against a varying displacement

Pair the smooth test error with an arbitrary field. The rate factors into a vanishing scalar and a fixed multiple of its L² norm.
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

def cost (M T : ℝ) (a : V d) (t δ : ℝ) :=
  ‖a‖ * (M * δ) + |t| * ‖a‖ * ((2 * M * δ ^ 2) * T)

theorem act_bound [NeZero d] (hg : Density d g) (hF : Signed d F)
    (hs : ∀ r, 1 < r → F r = 0) (b : Bounds v M) (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (t : ℝ) (a x e : V d) :
    |act g F v t δ a x e - localAction v a x e| ≤ cost M (total d F) a t δ * ‖e‖ := by
  rw [act,localAction,sub_neg_eq_add,add_right_comm]
  have hh : |t * ⟪e,a⟫ * remainderF F v δ x| ≤
      |t| * (‖e‖ * ‖a‖) * ((2*M*δ^2) * total d F) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _))
      (remainder_rate hF hs b hδ h₁ x) (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add (principal_rate hg b hδ x e a) hh).trans_eq ?_)
  unfold cost
  ring

theorem act_meas (hg : Density d g) (hF : Signed d F) (b : Bounds v M)
    (t δ : ℝ) (a : V d) (u : H Ω) :
    Measurable (fun x => act g F v t δ a x (u x)) := by
  have hv := b.smooth.continuous.measurable
  have hu := (Lp.stronglyMeasurable u).measurable
  have hm := hg.meas
  have hf := hF.measurable
  have h₁ : StronglyMeasurable (fun x => Probe.principal g v δ x (u x) a) := by
    unfold Probe.principal
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry angle difference
    fun_prop
  have h₂ : StronglyMeasurable (fun x => remainderF F v δ x) := by
    unfold remainderF
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry
    fun_prop
  exact h₁.measurable.add ((measurable_const.mul (hu.inner measurable_const)).mul h₂.measurable)

theorem test_gap [NeZero d] [IsFiniteMeasure (fieldMeasure Ω)] (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : Density d g) (hF : Signed d F)
    (hs : ∀ r, 1 < r → F r = 0) (b : Bounds v M) (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (t : ℝ) (a : V d) (u : H Ω) :
    |(∫ x, act g F v t δ a x (u x) ∂fieldMeasure Ω) -
      ∫ x, localAction v a x (u x) ∂fieldMeasure Ω| ≤
      cost M (total d F) a t δ * ((1 + (fieldMeasure Ω).real univ) * ‖u‖) := by
  have hi := local_int hΩ hb b a u
  let C := cost M (total d F) a t δ
  have ht : 0 ≤ total d F := integral_nonneg fun _ => abs_nonneg _
  have hM := b.nonneg
  have hn : 0 ≤ C := by unfold C cost; positivity
  have hu := ((Lp.memLp u).integrable (by norm_num)).norm.const_mul C
  have hei : ∀ᵐ x ∂fieldMeasure Ω,
      ‖act g F v t δ a x (u x) - localAction v a x (u x)‖ ≤ C * ‖u x‖ :=
    ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact act_bound hg hF hs b hδ h₁ t a x _
  have ha := hu.mono' ((act_meas hg hF b t δ a u).aestronglyMeasurable.sub hi.1) hei
  have hi' : Integrable (fun x => act g F v t δ a x (u x)) (fieldMeasure Ω) := by
    simpa only [Pi.add_apply,sub_add_cancel] using ha.add hi
  rw [← integral_sub hi' hi,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hu hei).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (displacement_l1 _) hn

#print axioms test_gap

end NonLocalLib.Application.P5.LocalLimit
