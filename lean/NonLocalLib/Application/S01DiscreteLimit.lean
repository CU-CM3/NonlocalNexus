module

public import NonLocalLib.Application.S01LimitEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S01 · cofinal paths and graph recovery

Compare the discrete solution with the continuous cutoff problem on
the same index. The comparison functions may be outside the limit form
domain. Only a small error at that cutoff is required.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S01

open Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : Family H} {c : ℝ} {f : StrongDual ℝ H}

/-- The trial space solves the bounded cutoff equation. -/
def Trial (B : Family H) (f : StrongDual ℝ H) (n : ℕ) (W : Submodule ℝ H) (y : H) :=
  y ∈ W ∧ ∀ w ∈ W, B n y w = f w

theorem Increasing.best (h : Increasing B c) {n : ℕ} {z y v : H}
    {W : Submodule ℝ H} (sol : ∀ x, B n z x = f x)
    (disc : Trial B f n W y) (hv : v ∈ W) :
    B n (y - z) (y - z) ≤ B n (v - z) (v - z) := by
  rw [← h.gap (sol _), ← h.gap (sol _)]
  exact sub_le_sub (sub_nonneg.mp (by
    rw [h.gap (disc.2 _ (W.sub_mem hv disc.1))]
    exact h.nonneg _ _)) le_rfl

theorem Increasing.comparison (h : Increasing B c) {n : ℕ} {z y v : H}
    {W : Submodule ℝ H} (sol : ∀ x, B n z x = f x)
    (disc : Trial B f n W y) (hv : v ∈ W) (u : H) :
    c * ‖y - z‖ ^ 2 ≤ 2 * B n (v - u) (v - u) + 2 * B n (u - z) (u - z) := by
  apply (h.lower n _).trans
  apply (h.best sol disc hv).trans
  simpa only [sub_add_sub_cancel] using h.sum n (v - u) (u - z)

/-- An arbitrary cofinal path of cutoff indices may be used. -/
theorem Increasing.recover [CompleteSpace H] (h : Increasing B c)
    {u : H} (exactSol : LimitEquation B f u)
    {r : ℕ → ℕ} (path : Tendsto r atTop atTop)
    {W : ℕ → Submodule ℝ H} {y : ℕ → H} (disc : ∀ n, Trial B f (r n) (W n) (y n))
    (recovery : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ v ∈ W n, B (r n) (v - u) (v - u) ≤ ε) :
    Tendsto y atTop (𝓝 u) := by
  obtain ⟨w, z, hw, eq, lim, small⟩ := h.limit f
  obtain rfl := h.unique exactSol hw
  have close : Tendsto (fun n => y n - z (r n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    rw [Metric.tendsto_nhds]
    intro ε he
    have hp : 0 < c * ε ^ 2 / 5 := by have := h.pos; positivity
    filter_upwards [recovery _ hp, (small.comp path).eventually (gt_mem_nhds hp)] with n h1 h2
    obtain ⟨v, hv, e⟩ := h1
    change B (r n) (u - z (r n)) (u - z (r n)) < _ at h2
    have b := h.comparison (eq (r n)) (disc n) hv u
    rw [Real.dist_eq, sub_zero, abs_norm]
    by_contra! hne
    have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hne 2) h.pos.le
    linarith
  simpa [Function.comp_def] using close.add (lim.comp path)

end NonLocalLib.Application.S01
