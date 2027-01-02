module

public import NonLocalLib.Application.S04EdgePolynomial
public import NonLocalLib.Application.S04ExactBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S04 · the hat quadrature and the exact artificial boundary

The last hat is integrated only up to the actual horizon. The earlier
hats vanish outside their two adjacent cells. The transformed load is
a finite sum of signed boundary crossings. All time integrals and all
unit-circle integrals in this result are exact.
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

/-- Formula (21) with the integration restricted to the interaction
interval. The positive-part hat implements (19), including the last cell. -/
def hatWeight (h δ β : ℝ) (γ : ℝ → ℝ) (m : ℕ) :=
  (∫ r in Ioo (0 : ℝ) δ, max 0 (1 - |r - m * h| / h) * r ^ β * γ r) /
    ((m : ℝ) * h) ^ β

-- claim: S04-result-1@2
/-- Equations (19)–(24) and (31)–(40) on the summable grid. The exact
finite system uses two bands of coefficients and has a unique extension.
The algebraic identities work for any real coefficients, so even the
quadrature specialization needs no sign condition for equivalence. -/
theorem hat_boundary (M N : ℕ) (h δ β : ℝ) (γ : ℝ → ℝ)
    (T : ℝ) (x : Grid) (hx : keep N x = x) :
    let a := hatWeight h δ β γ
    (∃ u, Whole (stencil M a) x T u) ∧
    (∀ u, Whole (stencil M a) x T u → Exact M N a x T (fun t => keep (N + M) (u t))) ∧
    (∀ q, Exact M N a x T q →
      Whole (stencil M a) x T (reconstruct N (stencil M a) q) ∧
      ∀ u, Whole (stencil M a) x T u →
        EqOn (reconstruct N (stencil M a) q) u (Icc 0 T) ∧
        EqOn (fun t => keep (N + M) (u t)) q (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, ∀ s i, beyond N s i → ghost N M a q s t i = u t i) ∧
    (∀ (u : Grid) (s : Bool) (θ : Turn),
      boundary N M a s θ (keep (N + M) u) = ∑ j ∈ band N M s, coefficient N M a s θ j * u j) ∧
    ∀ u : Grid, Tendsto (fun i => ‖u i‖) cofinite (𝓝 0) := by
  intro a
  obtain ⟨whole, restrict, extend, localize⟩ := exact_boundary M N a T x hx
  refine ⟨whole, restrict, extend, ?_, vanishes⟩
  intro u s θ
  rw [localize, boundary_sum]

#print axioms hat_boundary

end NonLocalLib.Application.S04
