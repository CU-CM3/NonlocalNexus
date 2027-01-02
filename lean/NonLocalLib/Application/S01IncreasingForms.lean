module

public import NonLocalLib.Core.Variational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S01 · monotone cutoff problems on a common pivot space

Take increasingly accurate cutoff forms in the same volume-constrained
L² space. Their continuous minimum values form a monotone bounded
sequence. Its tail controls every later minimizer in every earlier form.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S01

open Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A sequence of bounded symmetric forms on the common observation space. -/
abbrev Family (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  ℕ → H →L[ℝ] H →L[ℝ] ℝ

variable {B : Family H} {c : ℝ} {f : StrongDual ℝ H}

open Variational

structure Increasing (B : Family H) (c : ℝ) : Prop where
  pos : 0 < c
  symm : ∀ n x y, B n x y = B n y x
  lower : ∀ n x, c * ‖x‖ ^ 2 ≤ B n x x
  mono : ∀ x, Monotone (fun n => B n x x)

def objective (B : Family H) (f : StrongDual ℝ H) (n : ℕ) (x : H) :=
  B n x x - 2 * f x

theorem Increasing.nonneg (h : Increasing B c) (n : ℕ) (x : H) :
    0 ≤ B n x x := (mul_nonneg h.pos.le (sq_nonneg _)).trans (h.lower n x)

theorem Increasing.expand (h : Increasing B c) (n : ℕ) (x y : H) :
    B n (x - y) (x - y) = B n x x - 2 * B n x y + B n y y := by
  simp only [map_sub]
  change B n x x - B n y x - (B n x y - B n y y) = _
  rw [h.symm n y x]
  ring

theorem Increasing.gap (h : Increasing B c) {n : ℕ} {v u : H}
    (e : B n u (v - u) = f (v - u)) :
    objective B f n v - objective B f n u = B n (v - u) (v - u) := by
  rw [map_sub, map_sub] at e
  rw [h.expand, h.symm n v u, objective, objective]
  linarith

theorem Increasing.sum (h : Increasing B c) (n : ℕ) (x y : H) :
    B n (x + y) (x + y) ≤ 2 * B n x x + 2 * B n y y := by
  have j := h.nonneg n (x - y)
  rw [h.expand] at j
  simp only [map_add]
  change B n x x + B n y x + (B n x y + B n y y) ≤ _
  rw [h.symm n y x]
  linarith

theorem Increasing.minima [CompleteSpace H] (h : Increasing B c) (f : StrongDual ℝ H) :
    ∃ (z : ℕ → H) (M : ℝ), (∀ n v, B n (z n) v = f v) ∧
      Tendsto (fun n => objective B f n (z n)) atTop (𝓝 M) ∧
      (∀ n, objective B f n (z n) ≤ M) ∧
      ∀ n m, n ≤ m → B n (z m - z n) (z m - z n) ≤ M - objective B f n (z n) := by
  have good (n : ℕ) : IsCoercive (B n) :=
    ⟨c, h.pos, fun v => by rw [mul_assoc, ← sq]; exact h.lower n v⟩
  let z (n : ℕ) := solve (B n) (good n) f
  have e (n : ℕ) (v : H) : B n (z n) v = f v := solve_apply _ _ _ _
  let m (n : ℕ) := objective B f n (z n)
  have l (n : ℕ) (x : H) : m n ≤ objective B f n x :=
    sub_nonneg.mp ((h.gap (v := x) (u := z n) (e n _)).symm ▸ h.nonneg n (x - z n))
  have rise (x : H) {i j : ℕ} (hij : i ≤ j) :
      objective B f i x ≤ objective B f j x := sub_le_sub (h.mono x hij) le_rfl
  have mono : Monotone m := fun i j hij => (l i (z j)).trans (rise (z j) hij)
  have bd : BddAbove (range m) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa [objective] using l n 0
  refine ⟨z, ⨆ n, m n, e, tendsto_atTop_ciSup mono bd, fun n => le_ciSup bd n, ?_⟩
  intro n j hnj
  rw [← h.gap (e n _)]
  exact sub_le_sub ((rise (z j) hnj).trans (le_ciSup bd j)) le_rfl

end NonLocalLib.Application.S01
