module

public import NonLocalLib.Application.S04BoundaryBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S04 · two exterior traces and the finite set of retained rows

Padding can be specified on whole half-lines. Locality restricts the
values used by the retained equations to the adjacent M sites. The
residual on the complementary half-line has a closed homogeneous equation.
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

/-- Only the next M exterior sites on either side can reach a retained row. -/
def pad (B : ℕ) (q : Grid) (r : Bool → Grid) : Grid :=
  q + (r true - front B true (r true)) + (r false - front B false (r false))

theorem pad_at (B : ℕ) (q : Grid) (r : Bool → Grid) {i : ℤ} (hi : window B i) :
    pad B q r i = q i := by
  have h1 : inside B true i := by simpa [inside, outward] using hi.2
  have h2 : inside B false i := by simp [inside, outward]; unfold window at hi; omega
  simp [pad, front, h1, h2]

theorem restored (B : ℕ) (u : Grid) (le : N ≤ B) :
    pad B (keep B u) (fun s => tailMap N s u) = u := by
  apply lp.ext
  funext i
  by_cases h : window B i
  · rw [pad_at B _ _ h, keep, crop_at, ite_eq_left h]
  simp only [pad, front, keep, tailMap, crop_at, FunLike.coe_add, FunLike.coe_sub,
    Pi.add_apply, Pi.sub_apply]
  split_ifs <;> simp [inside, beyond, window, outward] at * <;> omega

/-- Right hand side of (37) using the supplied exterior traces. -/
def reduced (B : ℕ) (L : Operator) (q : Grid) (r : Bool → Grid) :=
  keep B (L (pad B q r))

theorem retained (q : Grid) (r : Bool → Grid) :
    keep N (reduced (N + M) (stencil M a) q r) = keep N (stencil M a q) := by
  rw [reduced, keep_large]
  apply lp.ext
  funext i
  simp only [keep, crop_at]
  split
  · apply nearby
    intro j l h
    exact pad_at _ _ _ (by unfold window at *; omega)
  · rfl

theorem residual (s : Bool) (q : Grid) (r : Bool → Grid)
    (supp : keep (N + M) q = q) :
    let L := stencil M a
    let B := N + M
    let d := r s - tailMap N s q
    front B s (L (r s) + edge N s L q - tailMap N s (reduced B L q r)) =
      front B s (L (front B s d)) := by
  intro L B d
  have eq : L (r s) + edge N s L q - tailMap N s (reduced B L q r) =
      L d + tailMap N s (L q - reduced B L q r) := by
    rw [edge_eq, map_sub]
    rw [map_sub]
    abel
  rw [eq]
  apply lp.ext
  funext i
  rw [front, crop_at, crop_at]
  split
  next hi =>
    simp only [FunLike.coe_add, Pi.add_apply, tailMap, crop_at]
    split
    next he =>
      have hi' : window B i := by
        cases s <;> simp [window, inside, outward, beyond] at * <;> omega
      simp only [FunLike.coe_sub, Pi.sub_apply, reduced, keep, crop_at, ite_eq_left hi']
      rw [← show L (q - pad B q r) i = L q i - L (pad B q r) i by rw [map_sub]; rfl,
        ← show L (d + (q - pad B q r)) i = L d i + L (q - pad B q r) i by rw [map_add]; rfl]
      apply nearby
      intro j lo up
      have hj : inside B (!s) j := by
        cases s <;> simp [inside, outward, beyond, B] at * <;> omega
      by_cases inB : inside B s j
      · have hj' : window B j := by
          cases s <;> simp [window, inside, outward, beyond, B] at * <;> omega
        simp [inB, pad_at B q r hj']
      have z : q j = 0 := by
        have hj' : ¬window B j := by
          cases s <;> simp [window, inside, outward, beyond, B] at * <;> omega
        calc
          _ = keep B q j := by rw [show keep B q = q from supp]
          _ = 0 := by rw [keep, crop_at, ite_eq_right hj']
      cases s <;> simp [pad, d, tailMap, z, front, inB, Bool.not_false, Bool.not_true] at hj ⊢ <;>
        simp [hj]
    next he =>
      rw [add_zero]
      apply nearby
      intro j lo up
      have hj : inside B s j := by
        unfold inside B
        unfold beyond at he
        have := outward_close s lo up
        omega
      rw [crop_at, ite_eq_left hj]
  · rfl

end NonLocalLib.Application.S04
