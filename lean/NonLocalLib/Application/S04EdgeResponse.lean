module

public import NonLocalLib.Application.S04TracePadding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S04 · the exact exterior response

The edge response evolves under the full stencil with a load determined
by the retained trace. Uniqueness is on the closed time interval, with
one-sided derivatives at its endpoints.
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

/-- The Volterra response to the spatial commutator at the chosen edge. -/
def trace (N : ℕ) (L : Operator) (q : ℝ → Grid) (s : Bool) : ℝ → Grid :=
  response L (fun t => edge N s L (q t)) 0

/-- Whole-line equation (22)–(24). Spatial decay follows from Grid. -/
def Whole (L : Operator) (x : Grid) (T : ℝ) (u : ℝ → Grid) :=
  u 0 = x ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt u (L (u t)) (Icc 0 T) t

/-- The retained rows evolve in continuous time and use exact traces. -/
def Cut (M N : ℕ) (a : ℕ → ℝ) (x : Grid) (T : ℝ) (q : ℝ → Grid) :=
  q 0 = x ∧ (∀ t ∈ Icc 0 T, keep (N + M) (q t) = q t) ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt q
      (reduced (N + M) (stencil M a) (q t) (fun s => trace N (stencil M a) q s t))
      (Icc 0 T) t

variable {x : Grid} {u q : ℝ → Grid} {L : Operator}

theorem whole_solution (L : Operator) (x : Grid) (T : ℝ) :
    Whole L x T (response L (fun _ => 0) x) := by
  obtain ⟨init, deriv⟩ := response_solves L (T := T)
    (b := fun _ => 0) continuousOn_const x
  exact ⟨init, fun t ht => by simpa only [add_zero] using deriv t ht⟩

theorem Whole.unique (h : Whole L x T u) (g : Whole L x T q) : EqOn u q (Icc 0 T) := by
  have sol (v : ℝ → Grid) (e : Whole L x T v) : Solves L (fun _ => 0) x T v :=
    ⟨e.1, fun t ht => by simpa only [add_zero] using e.2 t ht⟩
  exact ((sol _ h).eq_response continuousOn_const).trans
    ((sol _ g).eq_response continuousOn_const).symm

theorem trace_solves (N : ℕ) (L : Operator) (s : Bool) (hq : ContinuousOn q (Icc 0 T)) :
    Solves L (fun t => edge N s L (q t)) 0 T (trace N L q s) :=
  response_solves L ((edge N s L).continuous.comp_continuousOn hq) 0

theorem Cut.continuous (h : Cut M N a x T q) : ContinuousOn q (Icc 0 T) :=
  fun t ht => (h.2.2 t ht).continuousWithinAt

theorem Whole.trace_eq (h : Whole (stencil M a) x T u) (hx : keep N x = x) (s : Bool) :
    EqOn (fun t => tailMap N s (u t))
      (trace N (stencil M a) (fun t => keep (N + M) (u t)) s) (Icc 0 T) := by
  let L := stencil M a
  let q (t : ℝ) := keep (N + M) (u t)
  have hq : ContinuousOn q (Icc 0 T) := (keep (N + M)).continuous.comp_continuousOn
    (show ContinuousOn u (Icc 0 T) from fun t ht => (h.2 t ht).continuousWithinAt)
  have sol : Solves L (fun t => edge N s L (q t)) 0 T (fun t => tailMap N s (u t)) := by
    refine ⟨by dsimp only; rw [h.1, tail_zero hx], ?_⟩
    intro t ht
    dsimp only [L, q]
    rw [edge_keep, edge_eq, add_sub_cancel]
    exact (tailMap N s).hasFDerivAt.comp_hasDerivWithinAt t (h.2 t ht)
  exact sol.eq_response ((edge N s L).continuous.comp_continuousOn hq)

theorem Whole.restrict (h : Whole (stencil M a) x T u) (hx : keep N x = x) :
    Cut M N a x T (fun t => keep (N + M) (u t)) := by
  have hB : keep (N + M) x = x := by
    apply lp.ext
    funext i
    have e := congrArg (fun v : Grid => v i) hx
    change keep N x i = x i at e
    simp only [keep, crop_at] at *
    split_ifs at * <;> first | rfl | exact e | (unfold window at *; omega)
  refine ⟨by dsimp only; rw [h.1, hB], ?_, ?_⟩
  · intro t _
    apply lp.ext
    funext i
    by_cases hi : window (N + M) i <;> simp [keep, hi]
  · intro t ht
    dsimp only
    have e : (fun s => trace N (stencil M a) (fun t => keep (N + M) (u t)) s t) =
        (fun s => tailMap N s (u t)) :=
      funext fun s => (h.trace_eq hx s ht).symm
    rw [e, reduced, restored _ _ (Nat.le_add_right _ _)]
    exact (keep (N + M)).hasFDerivAt.comp_hasDerivWithinAt t (h.2 t ht)

end NonLocalLib.Application.S04
