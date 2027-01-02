module

public import NonLocalLib.Application.I5PhysicalLimit
public import NonLocalLib.Application.I5InversionLimit
public import NonLocalLib.Application.I5OptimalGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I5 · optimal sources for a shrinking full volume interaction

Fixed-load limits construct the local inverse. Dirichlet density is explicit.
Controls are ambient square integrable
functions vanishing outside the domain, so their norm equals the interior
norm. Each nonlinear optimization is reduced using the unique state operator.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open Isotropic BondScale BondGraph SourceForm
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ a c : ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

open Optimality

variable [Nontrivial E]

-- claim: I5-result-1@2
/-- Theorem 3.1 and the state and control part of Proposition 4.1 for a
normalized radial profile and zero volume data. Construct the symmetric
inverse at each horizon and for the local Poisson equation, obtain unique
minimizers, and prove strong L² convergence of their controls and states.
This version makes no assertion of convergence in the varying energy. -/
theorem physical_optima (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (trace : TraceDensity Ω) (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1))
    (r : ℕ → ℝ) (hr : ∀ n, r n ∈ Ioc (0 : ℝ) 1) (lim : Tendsto r atTop (𝓝 0))
    (target : X) {β : ℝ} (hβ : 0 < β) :
    let K : Set X := constraints Ω False bounded.measure_lt_top.ne
    ∃ (S : X →L[ℝ] X) (A : ℕ → X →L[ℝ] X),
      (∀ f, Poisson Ω f (S f) ∧ ∀ q, Poisson Ω f q → q = S f) ∧
      (∀ n, BondGraph.Solver univ Ω False k (r n) (A n)) ∧
      S.IsSymmetric ∧ (∀ n, (A n).IsSymmetric) ∧
      (∀ f, Tendsto (fun n => A n f) atTop (𝓝 (S f))) ∧
      (∃! z, z ∈ K ∧ IsMinOn (cost S target β) K z) ∧
      (∀ n, ∃! w, w ∈ K ∧ IsMinOn (cost (A n) target β) K w) ∧
      ∀ z, z ∈ K → IsMinOn (cost S target β) K z →
      ∀ w : ℕ → X, (∀ n, w n ∈ K ∧ IsMinOn (cost (A n) target β) K (w n)) →
        Tendsto w atTop (𝓝 z) ∧ Tendsto (fun n => A n (w n)) atTop (𝓝 (S z)) := by
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  obtain ⟨C, hc, inv⟩ := physical_inverses o bounded p mono
  choose A bound sym solve using fun n => (inv _ (hr n)).2
  choose q localEq unique conv using physical_fixed core o bounded p mono
    (fun n => (hr n).1) lim trace hc.le (fun n => (inv _ (hr n)).1) A bound solve
  obtain ⟨S, s, eq⟩ := assemble A bound sym q conv
  have fixed (f : X) : Tendsto (fun n => A n f) atTop (𝓝 (S f)) := by
    rw [eq]
    exact conv f
  let W := constraints Ω False bounded.measure_lt_top.ne
  refine ⟨S, A, ?_, solve, s, sym, fixed, ?_⟩
  · intro f
    rw [eq]
    exact ⟨localEq f, unique f⟩
  · exact distributedSource S A target hβ (K := (W : Set X)) ⟨0, W.zero_mem⟩
      (constraints_closed o.measurableSet False _) W.convex s sym fixed

#print axioms physical_optima

end NonLocalLib.Application.I5
