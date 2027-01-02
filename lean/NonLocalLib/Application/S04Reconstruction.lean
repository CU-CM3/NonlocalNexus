module

public import NonLocalLib.Application.S04EdgeResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S04 · unique extension of the retained solution

To exclude spurious finite solutions, compare each exterior response
with the retained tail on the entire opposite half-line. The difference
has zero initial value and solves a homogeneous bounded linear equation.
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

variable {x : Grid} {q : ℝ → Grid}

theorem Cut.matched (h : Cut M N a x T q) (hx : keep N x = x) (s : Bool)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    front (N + M) s (trace N (stencil M a) q s t - tailMap N s (q t)) = 0 := by
  let P := tailMap N s
  let F := front (N + M) s
  let L := stencil M a
  let r := trace N L q s
  let v (t : ℝ) := F (r t - P (q t))
  have resp := trace_solves N L s h.continuous
  have sol : Whole (F.comp L) 0 T v := by
    refine ⟨?_, ?_⟩
    · dsimp only [v, r, P]
      rw [resp.1, h.1, tail_zero hx, sub_self, map_zero]
    · intro t ht
      have d := F.hasFDerivAt.comp_hasDerivWithinAt t
        ((resp.2 t ht).sub (P.hasFDerivAt.comp_hasDerivWithinAt t (h.2.2 t ht)))
      have e := residual (a := a) s (q t) (fun j => trace N L q j t) (h.2.1 t ht)
      dsimp only [L, F, P] at d e
      rw [e] at d
      exact d
  have null : Whole (F.comp L) 0 T (fun _ => 0) := by
    refine ⟨rfl, fun t _ => ?_⟩
    rw [map_zero]
    exact hasDerivWithinAt_const _ _ _
  exact sol.unique null ht

/-- Reconstruct by adding the exact half-line responses to the core. -/
def reconstruct (N : ℕ) (L : Operator) (q : ℝ → Grid) (t : ℝ) :=
  keep N (q t) + trace N L q true t + trace N L q false t

theorem Cut.lift (h : Cut M N a x T q) (hx : keep N x = x) :
    Whole (stencil M a) x T (reconstruct N (stencil M a) q) := by
  let L := stencil M a
  have sol (s) := trace_solves N L s h.continuous
  refine ⟨?_, ?_⟩
  · unfold reconstruct
    rw [h.1, hx, (sol true).1, (sol false).1, add_zero, add_zero]
  · intro t ht
    have d := (((keep N).hasFDerivAt.comp_hasDerivWithinAt t (h.2.2 t ht)).add
      ((sol true).2 t ht)).add ((sol false).2 t ht)
    dsimp only at d
    rw [retained, edge_eq, edge_eq] at d
    have e : L (reconstruct N L q t) =
        keep N (L (q t)) + (L (trace N L q true t) +
          (tailMap N true (L (q t)) - L (tailMap N true (q t)))) +
          (L (trace N L q false t) + (tailMap N false (L (q t)) - L (tailMap N false (q t)))) := by
      have sum := congrArg L (split_grid N (q t))
      rw [map_add, map_add] at sum
      rw [reconstruct, map_add, map_add]
      have step : keep N (L (q t)) + tailMap N true (L (q t)) + tailMap N false (L (q t)) =
          L (keep N (q t)) + L (tailMap N true (q t)) + L (tailMap N false (q t)) :=
        (split_grid N _).trans sum.symm
      have core : keep N (L (q t)) = L (keep N (q t)) + L (tailMap N true (q t)) +
          L (tailMap N false (q t)) - tailMap N false (L (q t)) - tailMap N true (L (q t)) := by
        rw [← step]
        abel
      rw [core]
      abel
    change HasDerivWithinAt _ (L (reconstruct N L q t)) _ _
    rw [e]
    exact d

theorem Cut.agreement (h : Cut M N a x T q) (hx : keep N x = x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    keep (N + M) (reconstruct N (stencil M a) q t) = q t := by
  have e (s : Bool) : keep (N + M) (trace N (stencil M a) q s t) =
      keep (N + M) (tailMap N s (q t)) := by
    apply lp.ext
    funext i
    simp only [keep, crop_at]
    split
    next hi =>
      have hit : inside (N + M) s i := by
        cases s <;> simp [window, inside, outward] at * <;> omega
      have m := congrArg (fun z : Grid => z i) (h.matched hx s ht)
      simp only [front, crop_at, ite_eq_left hit, FunLike.coe_sub, Pi.sub_apply,
        FunLike.coe_zero, Pi.zero_apply, sub_eq_zero] at m
      exact m
    · rfl
  rw [reconstruct, map_add, map_add, e, e, ← map_add, ← map_add, split_grid]
  exact h.2.1 t ht

-- claim: S04-result-1@2
/-- The window equation with exact temporal memory is equivalent to the
infinite-grid initial value problem, with uniqueness on the time interval. -/
theorem discrete_equivalence (M : ℕ) (a : ℕ → ℝ) (hx : keep N x = x)
    (T : ℝ) :
    (∃ u, Whole (stencil M a) x T u ∧
      Cut M N a x T (fun t => keep (N + M) (u t))) ∧
    (∀ u, Whole (stencil M a) x T u →
      Cut M N a x T (fun t => keep (N + M) (u t))) ∧
    ∀ q, Cut M N a x T q →
      Whole (stencil M a) x T (reconstruct N (stencil M a) q) ∧
      ∀ u, Whole (stencil M a) x T u →
        EqOn (reconstruct N (stencil M a) q) u (Icc 0 T) ∧
        EqOn (fun t => keep (N + M) (u t)) q (Icc 0 T) := by
  have sol := whole_solution (stencil M a) x T
  refine ⟨⟨_, sol, sol.restrict hx⟩, fun _ h => h.restrict hx, ?_⟩
  intro q h
  refine ⟨h.lift hx, ?_⟩
  intro u hu
  have e := (h.lift hx).unique hu
  refine ⟨e, ?_⟩
  intro t ht
  dsimp only
  rw [← e ht]
  exact h.agreement hx ht

#print axioms discrete_equivalence

end NonLocalLib.Application.S04
