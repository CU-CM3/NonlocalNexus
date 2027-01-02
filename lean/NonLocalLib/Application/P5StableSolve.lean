module

public import NonLocalLib.Application.P5State
public import NonLocalLib.Application.P5SignedForm
public import NonLocalLib.Core.Variational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · A common coercivity threshold for signed perturbations

The energy space can depend on the horizon. A bound for the displacement
in terms of the strain is enough to make both the smallness condition
and the a priori estimate independent of that horizon.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open Variational

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace X]

/-- Quantitative absorption in the full graph norm. -/
theorem stable_solve (L : X →L[ℝ] Z) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Z →L[ℝ] ℝ)
    (C M t : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hn : ∀ u, ‖u‖ ^ 2 = ‖L u‖ ^ 2 + ‖A u‖ ^ 2)
    (hp : ∀ u, ‖L u‖ ^ 2 ≤ C * ‖A u‖ ^ 2)
    (hB : ∀ z, |B z z| ≤ M * ‖z‖ ^ 2) (ht : |t| * M * C ≤ 1/2) (b : Z) :
    ∃ u, (∀ v, ⟪A u,A v⟫ + t * B (L u) (L v) = ⟪b,L v⟫) ∧
      (∀ w, (∀ v, ⟪A w,A v⟫ + t * B (L w) (L v) = ⟪b,L v⟫) → w = u) ∧
      ‖L u‖ ^ 2 + ‖A u‖ ^ 2 ≤ (2 * (C+1) * ‖b‖) ^ 2 := by
  let E : X →L[ℝ] X →L[ℝ] ℝ := (innerSL ℝ).bilinearComp A A
  let D : X →L[ℝ] X →L[ℝ] ℝ := E + t • B.bilinearComp L L
  have hD (u v : X) : D u v = ⟪A u,A v⟫ + t * B (L u) (L v) := rfl
  have hl (u : X) : ‖u‖ ^ 2 ≤ 2 * (C+1) * D u u := by
    have he : |t * B (L u) (L u)| ≤ (1/2 : ℝ) * ‖A u‖ ^ 2 := by
      rw [abs_mul]
      calc
        _ ≤ |t| * (M * (C * ‖A u‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            ((hB _).trans (mul_le_mul_of_nonneg_left (hp _) hM)) (abs_nonneg _)
        _ = |t| * M * C * ‖A u‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    have hh : ‖A u‖ ^ 2 ≤ 2 * D u u := by
      rw [hD, real_inner_self_eq_norm_sq]
      linarith [(abs_le.mp he).1]
    calc
      _ ≤ (C+1) * ‖A u‖ ^ 2 := by rw [hn]; linarith [hp u]
      _ ≤ (C+1) * (2 * D u u) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  have hd : IsCoercive D := by
    refine ⟨(2 * (C+1))⁻¹, by positivity, fun u => ?_⟩
    rw [mul_assoc, ← sq, inv_mul_le_iff₀ (by positivity : 0 < 2 * (C+1))]
    exact hl u
  let f := (innerSL ℝ b).comp L
  let u := solve D hd f
  refine ⟨u,solve_apply D hd f,fun w hw => eq_solve D hd f hw,?_⟩
  have hlu : ‖L u‖ ≤ ‖u‖ := by
    nlinarith [hn u, sq_nonneg ‖A u‖, norm_nonneg u, norm_nonneg (L u)]
  have hu : ‖u‖ ≤ 2 * (C+1) * ‖b‖ := by
    by_cases hz : ‖u‖ = 0
    · rw [hz]
      positivity
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    rw [← sq, mul_assoc]
    refine (hl u).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [show D u u = ⟪b,L u⟫ from solve_apply D hd f u]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hlu (norm_nonneg _))
  rw [← hn]
  exact pow_le_pow_left₀ (norm_nonneg _) hu 2

#print axioms stable_solve

end NonLocalLib.Application.P5
