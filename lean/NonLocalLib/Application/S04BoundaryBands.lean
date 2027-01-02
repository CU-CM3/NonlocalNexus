module

public import NonLocalLib.Application.S04SpatialGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S04 · locality of the exterior forcing

A Boolean side selects the right or left half-line. In outward coordinates
the commutator is supported from −M+1 to M about the endpoint N. Values
outside the padded interval therefore make no contribution to the load.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S04

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open LinearEvolution CircleQuadrature
open scoped lp
variable {M N : ℕ} {a : ℕ → ℝ} {T : ℝ}

def outward (s : Bool) (j : ℤ) := if s then j else -j

def beyond (N : ℕ) (s : Bool) (i : ℤ) := (N : ℤ) < outward s i
def inside (N : ℕ) (s : Bool) (i : ℤ) := outward s i ≤ (N : ℤ)
def window (N : ℕ) (i : ℤ) := -(N : ℤ) ≤ i ∧ i ≤ (N : ℤ)

def tailMap (N : ℕ) (s : Bool) := crop (beyond N s)
def front (N : ℕ) (s : Bool) := crop (inside N s)
def keep (N : ℕ) := crop (window N)

/-- Full-space forcing for the equation of one exterior projection. -/
def edge (N : ℕ) (s : Bool) (L : Operator) : Operator :=
  (tailMap N s).comp L - L.comp (tailMap N s)

theorem edge_eq (s : Bool) (L : Operator) (u : Grid) :
    edge N s L u = tailMap N s (L u) - L (tailMap N s u) := rfl

theorem split_grid (N : ℕ) (u : Grid) :
    keep N u + tailMap N true u + tailMap N false u = u := by
  apply lp.ext
  funext i
  simp only [FunLike.coe_add, Pi.add_apply, keep, tailMap, crop_at]
  split_ifs
  all_goals simp [beyond, window, outward] at *
  all_goals omega

theorem keep_large (N M : ℕ) (u : Grid) :
    keep N (keep (N + M) u) = keep N u := by
  apply lp.ext
  funext i
  simp only [keep, crop_at]
  split_ifs <;> first | rfl | (unfold window at *; omega)

theorem tail_zero {x : Grid} (hx : keep N x = x) (s : Bool) :
    tailMap N s x = 0 := by
  rw [← hx]
  apply lp.ext
  funext i
  simp only [tailMap, keep, crop_at, FunLike.coe_zero, Pi.zero_apply]
  split_ifs <;> first | rfl | (cases s <;> simp [beyond, window, outward] at * <;> omega)

theorem outward_close (s : Bool) {i j : ℤ} (lo : i - M ≤ j) (hi : j ≤ i + M) :
    outward s i - M ≤ outward s j ∧ outward s j ≤ outward s i + M := by
  cases s <;> simp [outward] <;> omega

theorem edge_support (s : Bool) (u : Grid) {i : ℤ}
    (hi : outward s i ≤ (N : ℤ) - M ∨ (N : ℤ) + M < outward s i) :
    edge N s (stencil M a) u i = 0 := by
  rw [edge_eq]
  simp only [FunLike.coe_sub, Pi.sub_apply, tailMap, crop_at, sub_eq_zero]
  split_ifs with e <;> unfold beyond at e
  · apply nearby
    intro j l h
    rw [crop_at, ite_eq_left (show beyond N s j by unfold beyond; have := outward_close s l h; omega)]
  · symm
    rw [← show stencil M a 0 i = 0 from by simp]
    apply nearby
    intro j l h
    rw [crop_at, ite_eq_right (show ¬ beyond N s j by unfold beyond; have := outward_close s l h; omega)]
    rfl

theorem edge_keep (s : Bool) (u : Grid) :
    edge N s (stencil M a) (keep (N + M) u) = edge N s (stencil M a) u := by
  have e : edge N s (stencil M a) (u - keep (N + M) u) = 0 := by
    apply lp.ext
    funext i
    rw [edge_eq]
    simp only [FunLike.coe_sub, Pi.sub_apply, tailMap, crop_at,
      FunLike.coe_zero, Pi.zero_apply, sub_eq_zero]
    split_ifs with es
    · apply nearby
      intro j l h
      have := outward_close s l h
      rw [crop_at]
      split
      · rfl
      simp only [FunLike.coe_sub, Pi.sub_apply, keep, crop_at]
      have hj : window (N + M) j := by
        unfold window
        unfold beyond at *
        cases s <;> simp only [outward, Bool.false_eq_true, ite_true, ite_false] at * <;> omega
      rw [ite_eq_left hj, sub_self]
    · symm
      rw [← show stencil M a 0 i = 0 from by simp]
      apply nearby
      intro j l h
      have := outward_close s l h
      rw [crop_at]
      split
      · simp only [FunLike.coe_sub, Pi.sub_apply, keep, crop_at]
        have hj : window (N + M) j := by
          unfold window
          unfold beyond at *
          cases s <;> simp only [outward, Bool.false_eq_true, ite_true, ite_false] at * <;> omega
        rw [ite_eq_left hj, sub_self]
        rfl
      · rfl
  rw [map_sub, sub_eq_zero] at e
  exact e.symm

end NonLocalLib.Application.S04
