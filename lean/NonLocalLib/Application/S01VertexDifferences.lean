module

public import NonLocalLib.Application.S01MeshPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S01 · an affine interpolation estimate on chains of cells

On one cell, subtract the affine Taylor polynomial at one endpoint.
Only the difference of the two sets of barycentric weights enters the
estimate. On a straight segment the lengths of successive pieces add up
exactly. This allows cell boundaries to lie between the two test points.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S01

open Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open MeasureTheory JumpForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → ℝ} {h C M : ℝ} {x y : E}

/-- Uniform quadratic Taylor remainder on the test function. -/
def Remainder (F : E → ℝ) (M : ℝ) : Prop :=
  ∀ x, ∃ L : E →ₗ[ℝ] ℝ, ∀ z,
    |F z - (F x + L (z - x))| ≤ M * dist z x ^ 2

/-- On one segment take differences of the two nodal weight vectors.
Reproduction holds for every affine function, not only for constants. -/
def Element (F G : E → ℝ) (h C : ℝ) (x y : E) : Prop :=
  dist x y ≤ h ∧ ∃ (m : ℕ) (p : Fin m → E) (w : Fin m → ℝ),
    (∀ i, dist (p i) x ≤ h) ∧ (∑ i, |w i|) * h ≤ C * dist x y ∧
    (∀ (a : ℝ) (L : E →ₗ[ℝ] ℝ), (∑ i, w i * (a + L (p i - x))) = L (y - x)) ∧
    G y - G x = ∑ i, w i * F (p i)

/-- A finite subdivision of a segment into cell segments. -/
def Chain (F G : E → ℝ) (h C : ℝ) (x y : E) : Prop :=
  ∃ (n : ℕ) (q : ℕ → E), q 0 = x ∧ q n = y ∧
    (∀ i < n, Element F G h C (q i) (q (i+1))) ∧
    (∑ i ∈ Finset.range n, dist (q i) (q (i+1))) = dist x y

theorem Element.estimate (rem : Remainder F M) (pos : 0 ≤ M)
    (e : Element F G h C x y) :
    |(G y - F y) - (G x - F x)| ≤ M * (C + 1) * h * dist x y := by
  obtain ⟨small, m, p, w, near, shape, exactness, approx⟩ := e
  have nn := dist_nonneg.trans small
  obtain ⟨L, b⟩ := rem x
  let r := fun z => F z - (F x + L (z - x))
  have err : |∑ i, w i * r (p i)| ≤ M * C * h * dist x y := by
    calc
      _ ≤ ∑ i, |w i * r (p i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |w i| * (M * h ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((b _).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ dist_nonneg (near i) 2) pos)) (abs_nonneg _)
      _ = (∑ i, |w i|) * h * (M * h) := by rw [← Finset.sum_mul]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right shape (mul_nonneg pos nn)).trans_eq (by ring)
  have atY : |r y| ≤ M * h * dist x y := by
    apply (b y).trans
    rw [dist_comm y x, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right small dist_nonneg) pos
  have id : (G y - F y) - (G x - F x) = (∑ i, w i * r (p i)) - r y := by
    simp only [r, mul_sub, Finset.sum_sub_distrib, exactness, ← approx]
    ring
  rw [id]
  exact (abs_sub _ _).trans ((add_le_add err atY).trans_eq (by ring))

theorem Chain.estimate (rem : Remainder F M) (pos : 0 ≤ M)
    (e : Chain F G h C x y) :
    |(G x - F x) - (G y - F y)| ≤ M * (C + 1) * h * dist x y := by
  obtain ⟨n, q, start, finish, segments, len⟩ := e
  let r := fun i => G (q i) - F (q i)
  have a : |∑ i ∈ Finset.range n, (r (i+1) - r i)| ≤
      ∑ i ∈ Finset.range n, M * (C + 1) * h * dist (q i) (q (i+1)) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun i hi => (segments i (Finset.mem_range.mp hi)).estimate rem pos
  rw [Finset.sum_range_sub r, ← Finset.mul_sum, len] at a
  simpa only [r, start, finish, abs_sub_comm (G y - F y)] using a

end NonLocalLib.Application.S01
