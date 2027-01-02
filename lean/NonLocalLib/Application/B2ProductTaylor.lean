module

public import NonLocalLib.Application.B2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B2 · Cancellation of the cubic term in a bond product

Tao, Tian and Du (2019), p. 1058. A centered product of two smooth
increments has a fourth-order remainder. All derivative bounds are
uniform in the base point, including near a shrinking horizon.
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

structure SmoothBound (u : E → ℝ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ 3 u
  pos : 0 ≤ M
  first : ∀ x, ‖fderiv ℝ u x‖ ≤ M
  second : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M
  third : ∀ x, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M

theorem smooth_bound (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    ∃ M, SmoothBound u M := by
  obtain ⟨M,hM,h⟩ := hs.exists_bound_iteratedFDeriv hu 3
  refine ⟨M,hu.of_le (by simp),hM,?_,h 2 (by decide),h 3 le_rfl⟩
  intro x
  rw [← norm_iteratedFDeriv_one]
  exact h 1 (by decide) x

def inc (u : E → ℝ) (x z : E) := u (x + z) - u x

theorem inc_bounds (b : SmoothBound u M) (x z : E) (hz : ‖z‖ ≤ 1) :
    |fderiv ℝ u x z| ≤ M * ‖z‖ ∧
    |inc u x z - fderiv ℝ u x z - quad u x z / 2| ≤ M / 2 * ‖z‖ ^ 3 ∧
    |inc u x z - fderiv ℝ u x z| ≤ M * ‖z‖ ^ 2 ∧
    |inc u x z| ≤ 2 * M * ‖z‖ := by
  have hp := b.pos
  have h₁ : |fderiv ℝ u x z| ≤ M * ‖z‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ u x).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (b.first _) (norm_nonneg _))
  have h₂ : |quad u x z| ≤ M * ‖z‖ ^ 2 :=
    (quad_bound u x z).trans (mul_le_mul_of_nonneg_right (b.second _) (sq_nonneg _))
  have h₃ : |inc u x z - fderiv ℝ u x z - quad u x z / 2| ≤ M / 2 * ‖z‖ ^ 3 :=
    remainder b.smooth b.third x z
  have h₄ : |inc u x z - fderiv ℝ u x z| ≤ M * ‖z‖ ^ 2 := by
    have mon : ‖z‖ ^ 3 ≤ ‖z‖ ^ 2 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (sq_nonneg _) hz
    have h₅ := h₃.trans (mul_le_mul_of_nonneg_left mon (by positivity))
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h₂).1,(abs_le.mp h₅).1],
      by linarith [(abs_le.mp h₂).2,(abs_le.mp h₅).2]⟩
  have mon : ‖z‖ ^ 2 ≤ ‖z‖ := by
    rw [sq]
    exact mul_le_of_le_one_right (norm_nonneg _) hz
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_left mon hp)
  exact ⟨h₁,h₃,h₄,abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1,(abs_le.mp h₅).1],
    by linarith [(abs_le.mp h₁).2,(abs_le.mp h₅).2]⟩⟩

def approx (u v : E → ℝ) (x z : E) :=
  fderiv ℝ u x z * fderiv ℝ v x z +
  fderiv ℝ u x z * (quad v x z / 2) + fderiv ℝ v x z * (quad u x z / 2)

theorem product_remainder (b : SmoothBound u M) (c : SmoothBound v N)
    (x z : E) (hz : ‖z‖ ≤ 1) :
    |inc u x z * inc v x z - approx u v x z| ≤ 2 * M * N * ‖z‖ ^ 4 := by
  obtain ⟨hu,h₁,h₃,_⟩ := inc_bounds b x z hz
  obtain ⟨hv,h₂,h₄,_⟩ := inc_bounds c x z hz
  have hm := b.pos
  have hn := c.pos
  have id : inc u x z * inc v x z - approx u v x z =
      (inc u x z - fderiv ℝ u x z) * (inc v x z - fderiv ℝ v x z) +
      fderiv ℝ u x z * (inc v x z - fderiv ℝ v x z - quad v x z / 2) +
      fderiv ℝ v x z * (inc u x z - fderiv ℝ u x z - quad u x z / 2) := by
    unfold approx
    ring
  rw [id]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  exact (add_le_add (add_le_add (mul_le_mul h₃ h₄ (abs_nonneg _) (by positivity))
    (mul_le_mul hu h₂ (abs_nonneg _) (by positivity)))
    (mul_le_mul hv h₁ (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem centered_bound (b : SmoothBound u M) (c : SmoothBound v N)
    (x z : E) (hz : ‖z‖ ≤ 1) :
    |inc u x z * inc v x z + inc u x (-z) * inc v x (-z) -
      2 * (fderiv ℝ u x z * fderiv ℝ v x z)| ≤ 4 * M * N * ‖z‖ ^ 4 := by
  have neg (w : E → ℝ) : quad w x (-z) = quad w x z := by
    simpa using (quad_smul w x z (-1))
  have hp := product_remainder b c x z hz
  have hm := product_remainder b c x (-z) (by rwa [norm_neg])
  rw [norm_neg] at hm
  have ha : approx u v x z + approx u v x (-z) = 2 * (fderiv ℝ u x z * fderiv ℝ v x z) := by
    simp only [approx,map_neg,neg]
    ring
  rw [← ha,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hp hm).trans_eq (by ring))

#print axioms centered_bound

end NonLocalLib.Application.B2
