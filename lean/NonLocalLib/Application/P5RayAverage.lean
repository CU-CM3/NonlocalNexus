module

public import NonLocalLib.Application.P5DirectedChord
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · Recovering transverse increments from a ball of rays

Split an arbitrary direction q into w and q−w, apply the
three-point estimate in each direction and average in w. All four
translated rays fit inside the same ball of radius 3R.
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

theorem add_direction (hf : MemLp f 2 volume) (z q w : V d) :
    jump f z q ≤ 16 * ray f z + 8 * ((ray f w + ray f (w + -z)) +
      (ray f (w + -q) + ray f (w + (z-q)))) := by
  have h : jump f z q ≤ 2 * (jump f z w + jump f z (q-w)) := by
    have h₁ := (inc_lp hf z w).integrable_sq
    have h₂ := (inc_lp hf z (q-w)).integrable_sq
    rw [jump,jump,jump,← integral_add h₁ h₂,← integral_const_mul]
    apply integral_mono (inc_lp hf z q).integrable_sq ((h₁.add h₂).const_mul _)
    intro x
    simp only [inc,inner_sub_right,Pi.add_apply]
    linarith only [sq_nonneg (⟪f (x+z)-f x,q⟫ - 2*⟪f (x+z)-f x,w⟫)]
  have h₁ := jump_ray hf z w
  have h₂ := jump_ray hf z (q-w)
  rw [← ray_reverse f (z-w),show -(z-w) = w + -z by abel] at h₁
  rw [← ray_reverse f (q-w),show -(q-w) = w + -q by abel,
    show z-(q-w) = w+(z-q) by abel] at h₂
  linarith only [h,h₁,h₂]

def budgetRay (f : V d → V d) (R : ℝ) := (ball 0 (3*R)).indicator (ray f)

theorem ray_avg {y : V d} (hy : ‖y‖ ≤ 2*R) (hi : Integrable (budgetRay f R)) :
    IntegrableOn (fun w => ray f (w+y)) (ball 0 R) ∧
    (∫ w in ball 0 R, ray f (w+y)) ≤ ∫ z, budgetRay f R z := by
  have h : (ball (0 : V d) R).indicator (fun w => ray f (w+y)) =
      (ball 0 R).indicator (fun w => budgetRay f R (w+y)) := by
    funext w
    by_cases hw : w ∈ ball (0 : V d) R
    · have hw' : w+y ∈ ball (0 : V d) (3*R) := by
        rw [mem_ball,dist_zero_right] at hw ⊢
        linarith [norm_add_le w y]
      rw [indicator_of_mem hw,indicator_of_mem hw,budgetRay,indicator_of_mem hw']
    rw [indicator_of_notMem hw,indicator_of_notMem hw]
  rw [← integrable_indicator_iff measurableSet_ball,← integral_indicator measurableSet_ball,h]
  have h' := hi.comp_add_right y
  refine ⟨h'.indicator measurableSet_ball,?_⟩
  rw [← integral_add_right_eq_self (budgetRay f R) y]
  apply integral_mono (h'.indicator measurableSet_ball) h'
  intro w
  by_cases hw : w ∈ ball (0 : V d) R
  · rw [indicator_of_mem hw]
  rw [indicator_of_notMem hw]
  exact indicator_nonneg (fun _ _ => jump_nn _ _ _) _

def ballMass (d : ℕ) (R : ℝ) := volume.real (ball (0 : V d) R)
theorem ballMass_pos (d : ℕ) (hR : 0 < R) : 0 < ballMass d R :=
  ENNReal.toReal_pos (measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne

theorem transverse (hf : MemLp f 2 volume) (hR : 0 < R) (hi : Integrable (budgetRay f R))
    {z q : V d} (hz : ‖z‖ ≤ R) (hq : ‖q‖ ≤ R) :
    jump f z q ≤ 16 * ray f z + 32 * (∫ p, budgetRay f R p) / ballMass d R := by
  obtain ⟨ha,ea⟩ := ray_avg (y:=0) (by rw [norm_zero]; positivity) hi
  simp only [add_zero] at ha ea
  obtain ⟨hb,eb⟩ := ray_avg (y:=-z) (by rw [norm_neg]; linarith) hi
  obtain ⟨hc,ec⟩ := ray_avg (y:=-q) (by rw [norm_neg]; linarith) hi
  obtain ⟨hd,ed⟩ := ray_avg (y:=z-q) (by linarith [norm_sub_le z q]) hi
  have hpos := ballMass_pos d hR
  have hL : IntegrableOn (fun _ : V d => jump f z q) (ball 0 R) :=
    integrableOn_const measure_ball_lt_top.ne
  have hK : IntegrableOn (fun _ : V d => 16 * ray f z) (ball 0 R) :=
    integrableOn_const measure_ball_lt_top.ne
  have h := integral_mono hL (hK.add (((ha.add hb).add (hc.add hd)).const_mul 8))
    (fun w => add_direction hf z q w)
  rw [integral_add' hK (((ha.add hb).add (hc.add hd)).const_mul 8),
    integral_const_mul 8,integral_add' (ha.add hb) (hc.add hd),integral_add' ha hb,integral_add' hc hd,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at h
  rw [← sub_le_iff_le_add',le_div_iff₀ hpos]
  unfold ballMass
  linarith only [h,ea,eb,ec,ed]

#print axioms transverse

end NonLocalLib.Application.P5.Directional
