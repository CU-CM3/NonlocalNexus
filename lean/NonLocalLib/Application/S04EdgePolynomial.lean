module

public import NonLocalLib.Application.S04TraceInversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S04 · outward and inward boundary weights in (32)

A shifted basis vector contributes to the forcing only when the shift
crosses the boundary. Changes of origin and reflection are absorbed by
the global character at the arrival site.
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

def pulse (j : ℤ) (z : ℂ) : Grid := lp.single 1 j z

theorem pulse_at (j : ℤ) (z : ℂ) (i : ℤ) :
    pulse j z i = if i = j then z else 0 := by
  by_cases e : i = j
  · subst i
    simp [pulse]
  rw [pulse, lp.single_apply_ne _ _ _ e, ite_eq_right e]

theorem move_pulse (j k : ℤ) (z : ℂ) : move k (pulse j z) = pulse (j - k) z := by
  apply lp.ext
  funext i
  simp only [move_at, pulse_at, eq_sub_iff_add_eq]

theorem crop_pulse (P : ℤ → Prop) (j : ℤ) (z : ℂ) :
    crop P (pulse j z) = if P j then pulse j z else 0 := by
  apply lp.ext
  funext i
  by_cases h : i = j
  · subst i
    by_cases hj : P j <;> simp [hj]
  by_cases hj : P j <;> simp [hj, pulse_at, h]

theorem read_pulse (θ : Turn) (j : ℤ) (z : ℂ) : evaluate θ (pulse j z) = χ θ j * z := by
  change (∑' i, χ θ i * pulse j z i) = _
  rw [tsum_eq_single j]
  · simp [pulse_at]
  · intro i hi
    simp [pulse_at, hi]

/-- A unit jump across the exterior indicator carries the arrival
character with a plus sign when entering and a minus sign when leaving. -/
def crossing (N : ℕ) (s : Bool) (θ : Turn) (j i : ℤ) : ℂ :=
  (if beyond N s i then χ θ i else 0) - (if beyond N s j then χ θ i else 0)

/-- Coefficient of the single retained value at site j in (32), in
whole-line coordinates. -/
def coefficient (N M : ℕ) (a : ℕ → ℝ) (s : Bool) (θ : Turn) (j : ℤ) :=
  ∑ m ∈ Finset.Icc 1 M, a m •
    (crossing N s θ j (j + m) + crossing N s θ j (j - m))

theorem coefficient_pulse (s : Bool) (θ : Turn) (j : ℤ) (z : ℂ) :
    evaluate θ (edge N s (stencil M a) (pulse j z)) = coefficient N M a s θ j * z := by
  rw [edge_eq]
  simp only [tailMap, crop_pulse, coefficient, Finset.sum_mul]
  by_cases p : beyond N s j
  · simp only [ite_eq_left p, stencil, FunLike.coe_sum, Finset.sum_apply,
      map_sum, map_sub]
    simp_rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    by_cases l : beyond N s (j + m) <;> by_cases r : beyond N s (j - m) <;>
      simp [l, r, p, crossing, read_pulse, move_pulse, crop_pulse] <;> ring
  · simp only [ite_eq_right p, map_zero, sub_zero, stencil, FunLike.coe_sum, Finset.sum_apply,
      map_sum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases l : beyond N s (j + m) <;> by_cases r : beyond N s (j - m) <;>
      simp [l, r, p, crossing, read_pulse, move_pulse, crop_pulse] <;> ring

theorem zero_past_band (s : Bool) (θ : Turn) (j : ℤ)
    (h : outward s j ≤ (N : ℤ) - M ∨ (N : ℤ) + M < outward s j) :
    coefficient N M a s θ j = 0 := by
  unfold coefficient
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨_, le⟩ := Finset.mem_Icc.mp hm
  have e (i : ℤ) (hi : j - M ≤ i) (hi' : i ≤ j + M) :
      beyond N s i ↔ beyond N s j := by
    unfold beyond
    have := outward_close s hi hi'
    omega
  simp [crossing, e (j + m) (by omega) (by omega), e (j - m) (by omega) (by omega)]

theorem split_retained (B : ℕ) (u : Grid) :
    keep B u = ∑ i ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), pulse i (u i) := by
  apply lp.ext
  funext j
  simp only [keep, crop_at, FunLike.coe_sum, Finset.sum_apply, pulse_at,
    Finset.sum_ite_eq, Finset.mem_Icc, window]
  by_cases hj : -(B : ℤ) ≤ j ∧ j ≤ (B : ℤ) <;> simp [hj]

-- claim: S04-result-1@2
/-- An exact finite forcing polynomial in the original nodal values.
Only the 2M sites in the boundary band can have nonzero coefficients. -/
theorem boundary_sum (s : Bool) (θ : Turn) (u : Grid) :
    boundary N M a s θ u = ∑ j ∈ band N M s, coefficient N M a s θ j * u j := by
  rw [← edge_polynomial, ← edge_keep s u, split_retained, map_sum, map_sum]
  simp_rw [coefficient_pulse]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [band, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    simpa using hi.1
  · intro i hi j
    have ex : outward s i ≤ (N : ℤ) - M ∨ (N : ℤ) + M < outward s i := by
      simp only [band, Finset.mem_filter, Finset.mem_Icc, Nat.cast_add] at hi j
      omega
    rw [zero_past_band s θ i ex, zero_mul]

#print axioms boundary_sum

end NonLocalLib.Application.S04
