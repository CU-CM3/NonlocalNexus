module

public import NonLocalLib.Application.C7Cancellation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · operator stability under controlled cancellation

Use the strengthened lower row bound for the antisymmetric part. The
constant controls the whole graph norm, including both displacement and
projected bonds. The bounded inverse is chosen before the two dual loads.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open C7Graph C7Comparison C7Forms C7Truncation C7Shift C7Cancellation
open NonLocalLib.Core.Variational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {C D P : ℝ}

theorem controlled_inverse (Ω : Set E) (k a t : E × E → ℝ)
    (hk : ∀ z, 0 ≤ k z) (h : Comparison (system Ω k a t) C D)
    (hc : Cancellation (system Ω k a t)) (hP : 0 ≤ P)
    (pk : ∀ u : (system Ω k a t).space,
      ‖(system Ω k a t).state u‖ ^ 2 ≤ P * ‖(system Ω k a t).field u‖ ^ 2) :
    ∃ A : StrongDual ℝ (system Ω k a t).space →L[ℝ] (system Ω k a t).space,
      (∀ f, ‖A f‖ ≤ 2 * (P + 1) * ‖f‖) ∧
      (∀ f u, (∀ v, weak (system Ω k a t) u v = f v) ↔ u = A f) ∧
      ∀ f g, ‖A f - A g‖ ≤ 2 * (P + 1) * ‖f - g‖ := by
  have pos : 0 < (2 * (P + 1))⁻¹ := by positivity
  have coerc (u : (system Ω k a t).space) :
      (2 * (P + 1))⁻¹ * ‖u‖ ^ 2 ≤ form h u u := coercive h hc hP pk u
  have good : IsCoercive (form h) := ⟨_, pos, fun u => by
    rw [mul_assoc, ← sq]
    exact coerc u⟩
  let A := solve (form h) good
  have bd (f : StrongDual ℝ (system Ω k a t).space) :
      ‖A f‖ ≤ 2 * (P + 1) * ‖f‖ := by
    simpa only [div_inv_eq_mul, mul_comm ‖f‖] using
      solve_norm_le (form h) good f pos coerc
  refine ⟨A, bd, ?_, ?_⟩
  · intro f u
    have eq (x y : (system Ω k a t).space) :
        weak (system Ω k a t) x y = form h x y := (variational h hk x y).symm
    simp_rw [eq]
    exact ⟨eq_solve (form h) good f, fun e v => by rw [e]; exact solve_apply _ _ _ _⟩
  · intro f g
    rw [← map_sub]
    exact bd _

end NonLocalLib.Application.C7
