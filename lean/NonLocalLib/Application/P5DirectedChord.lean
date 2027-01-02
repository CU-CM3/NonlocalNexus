module

public import NonLocalLib.Application.P5VanishingCollar
public import NonLocalLib.Core.BondLimit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · The transposed product of two directional differences

A translation interchanges the two backward adjoints of commuting
differences. This controls the cross term using only longitudinal
increments along the two individual directions.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5.Directional

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open JumpSpace Probe BondHistory RadialMoment BoundedAverage
variable {d : ℕ} {Ω U : Set (V d)} {ρ g : ℝ → ℝ} {δ D R a c : ℝ}
    {f : V d → V d} {w : V d → ℝ}

def inc (f : V d → V d) (z w x : V d) : ℝ := ⟪f (x+z)-f x,w⟫
def jump (f : V d → V d) (z w : V d) := ∫ x, (inc f z w x)^2
def ray (f : V d → V d) (z : V d) := jump f z z

theorem jump_nn (f : V d → V d) (z w : V d) : 0 ≤ jump f z w :=
  integral_nonneg fun _ => sq_nonneg _

theorem inc_lp (hf : MemLp f 2 volume) (z w : V d) :
    MemLp (inc f z w) 2 volume :=
  ((hf.comp_measurePreserving (measurePreserving_add_right volume z)).sub hf).inner_const w

theorem inc_product (hf : MemLp f 2 volume) (z w z' w' : V d) :
    Integrable (fun x => inc f z w x * inc f z' w' x) :=
  (inc_lp hf z w).integrable_mul (inc_lp hf z' w')

theorem ray_reverse (f : V d → V d) (z : V d) : ray f (-z) = ray f z := by
  rw [ray,ray,jump,jump,← integral_add_right_eq_self (fun x => inc f z z x ^ 2) (-z)]
  apply integral_congr_ae
  filter_upwards with x
  simp [inc,inner_sub_left]

theorem transfer_product (hf : MemLp f 2 volume) (z w : V d) :
    (∫ x, inc f z w x * inc f w z x) = ∫ x, inc f (-w) w x * inc f (-z) z x := by
  let P (a b : V d) (x : V d) := ⟪f (x+a),w⟫ * ⟪f (x+b),z⟫
  have hi (a b : V d) : Integrable (P a b) :=
    ((hf.comp_measurePreserving (measurePreserving_add_right volume a)).inner_const w).integrable_mul
      ((hf.comp_measurePreserving (measurePreserving_add_right volume b)).inner_const z)
  have ht (a b : V d) : (∫ x, P a b x) = ∫ x, P (-b) (-a) x := by
    rw [← integral_add_right_eq_self (P (-b) (-a)) (a+b)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [P,show x+(a+b)+ -b = x+a by abel,show x+(a+b)+ -a = x+b by abel]
  have hs (a b : V d) : (∫ x, inc f a w x * inc f b z x) =
      (∫ x, P a b x) - (∫ x, P a 0 x) - (∫ x, P 0 b x) + ∫ x, P 0 0 x := by
    rw [← integral_sub' (hi a b) (hi a 0),
      ← integral_sub' ((hi a b).sub (hi a 0)) (hi 0 b),
      ← integral_add (((hi a b).sub (hi a 0)).sub (hi 0 b)) (hi 0 0)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [inc,inner_sub_left,Pi.sub_apply,P,add_zero]
    ring
  rw [hs,hs,ht z w,ht z 0,ht 0 w,neg_zero]
  ring

theorem cross_bound (hf : MemLp f 2 volume) (z w : V d) :
    -(ray f w + ray f z) ≤ 2 * ∫ x, inc f z w x * inc f w z x := by
  rw [transfer_product hf,← ray_reverse f w,← ray_reverse f z,ray,ray,jump,jump,
    ← integral_add (inc_lp hf (-w) (-w)).integrable_sq (inc_lp hf (-z) (-z)).integrable_sq,
    ← integral_neg,← integral_const_mul]
  apply integral_mono ((inc_lp hf (-w) (-w)).integrable_sq.add
    (inc_lp hf (-z) (-z)).integrable_sq).neg ((inc_product hf _ _ _ _).const_mul _)
  intro x
  simp only [inc,Pi.neg_apply,Pi.add_apply,inner_neg_right]
  linarith only [sq_nonneg (⟪f (x + -w) - f x,w⟫ + ⟪f (x + -z) - f x,z⟫)]

theorem three_squares (a b c : ℝ) :
    (a+b-c)^2 ≤ 3*(a^2+b^2+c^2) := by
  linarith only [sq_nonneg (a-b),sq_nonneg (a+c),sq_nonneg (b+c)]

theorem jump_ray (hf : MemLp f 2 volume) (z w : V d) :
    jump f z w ≤ 4 * (ray f z + ray f w + ray f (z-w)) := by
  have hz := (inc_lp hf z z).integrable_sq
  have hw := (inc_lp hf w w).integrable_sq
  have hzw := (inc_lp hf z w).integrable_sq
  have hk := (inc_lp hf (z-w) (z-w)).integrable_sq.comp_add_right w
  have hp := (inc_product hf z w w z).const_mul 2
  have h : jump f z w + 2*(∫ x, inc f z w x * inc f w z x) ≤
      3*(ray f z + ray f w + ray f (z-w)) := by
    unfold ray jump
    rw [← integral_add' hz hw,← integral_add_right_eq_self (fun x => inc f (z-w) (z-w) x ^ 2) w,
        ← integral_add (hz.add hw) hk,← integral_const_mul,← integral_const_mul,
        ← integral_add hzw hp]
    apply integral_mono (hzw.add hp) (((hz.add hw).add hk).const_mul _)
    intro x
    have eq : inc f z w x + inc f w z x =
        inc f z z x + inc f w w x - inc f (z-w) (z-w) (x+w) := by
      simp only [inc,show x+w+(z-w) = x+z by abel,inner_sub_left,inner_sub_right]
      ring
    simp only [Pi.add_apply]
    have h' := three_squares (inc f z z x) (inc f w w x) (inc f (z-w) (z-w) (x+w))
    rw [← eq] at h'
    linarith only [h',sq_nonneg (inc f w z x)]
  have h0 : 0 ≤ ray f (z-w) := jump_nn _ _ _
  linarith only [h,h0,cross_bound hf z w]

#print axioms cross_bound
#print axioms jump_ray

end NonLocalLib.Application.P5.Directional
