module

public import NonLocalLib.Application.S04Reconstruction
public import NonLocalLib.Application.S04GridSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S04 · contour recovery of the two boundary responses

Use the bilateral transform of a zero-padded exterior response. The forcing
is a finite polynomial supported on the boundary band, evaluated from the
retained values. One full turn extracts the exact coefficient.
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

/-- Both bands are indexed in whole-line coordinates. -/
def band (N M : ℕ) (s : Bool) :=
  (Finset.Icc (-((N : ℤ) + M)) ((N : ℤ) + M)).filter
    (fun i => (N : ℤ) - M < outward s i ∧ outward s i ≤ (N : ℤ) + M)

/-- Finite polynomial for the boundary terms of the transformed equation. -/
def boundary (N M : ℕ) (a : ℕ → ℝ) (s : Bool) (θ : Turn) (u : Grid) : ℂ :=
  ∑ i ∈ band N M s, χ θ i * edge N s (stencil M a) u i

theorem edge_polynomial (s : Bool) (θ : Turn) (u : Grid) :
    evaluate θ (edge N s (stencil M a) u) = boundary N M a s θ u := by
  unfold boundary
  change (∑' i : ℤ, χ θ i * (edge N s (stencil M a) u) i) = _
  apply tsum_eq_sum
  intro i hi
  have ex : outward s i ≤ (N : ℤ) - M ∨ (N : ℤ) + M < outward s i := by
    simp only [band, Finset.mem_filter, Finset.mem_Icc] at hi
    cases s <;> simp [outward] at * <;> omega
  rw [edge_support s u ex, mul_zero]

/-- Equations (32)–(34) with both tails in global coordinates. -/
def history (N M : ℕ) (a : ℕ → ℝ) (q : ℝ → Grid) (s : Bool) (t : ℝ) (θ : Turn) :=
  ∫ r in (0 : ℝ)..t, Complex.exp ((t-r) • symbol M a θ) * boundary N M a s θ (q r)

theorem trace_mode (s : Bool) (θ : Turn) {q : ℝ → Grid} (hq : ContinuousOn q (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    evaluate θ (trace N (stencil M a) q s t) = history N M a q s t θ := by
  let L := stencil M a
  let g (r : ℝ) := evaluate θ (edge N s L (q r))
  have cont : ContinuousOn g (Icc 0 T) := (evaluate θ).continuous.comp_continuousOn
    ((edge N s L).continuous.comp_continuousOn hq)
  have eq := trace_solves N L s hq
  have sol : Solves (scale (symbol M a θ)) g 0 T
      (fun r => evaluate θ (trace N L q s r)) := by
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [eq.1, map_zero]
    · intro r hr
      have d := (evaluate θ).hasFDerivAt.comp_hasDerivWithinAt r (eq.2 r hr)
      rw [map_add, show L = stencil M a from rfl, diagonal] at d
      exact d
  refine (sol.eq_response cont ht).trans ((scalar_response _ cont ht).trans ?_)
  unfold history g L
  simp_rw [edge_polynomial]

/-- Unit-circle integrals giving a ghost value at any exterior site. -/
def ghost (N M : ℕ) (a : ℕ → ℝ) (q : ℝ → Grid) (s : Bool) (t : ℝ) (j : ℤ) :=
  ∫ θ : ℝ in (0 : ℝ)..1, AddCircle.fourier (-j) (θ : Turn) • history N M a q s t θ

theorem inversion_at (s : Bool) {q : ℝ → Grid} (hq : ContinuousOn q (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) (j : ℤ) :
    ghost N M a q s t j = trace N (stencil M a) q s t j := by
  have eq (θ : Turn) : history N M a q s t θ =
      series (fun i => trace N (stencil M a) q s t i) θ :=
    (trace_mode s θ hq ht).symm.trans (as_series _ _)
  unfold ghost
  simp_rw [eq]
  exact inversion (grid_sum _) _

end NonLocalLib.Application.S04
