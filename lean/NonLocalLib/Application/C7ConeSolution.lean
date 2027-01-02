module

public import NonLocalLib.Application.C7ConeGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · the solution operator in the coordinates of Theorem 3.1

Use the cone Poincaré estimate on the projected graph. The factor one half
in the energy bilinear form is kept when constructing the inverse.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open C7Graph C7Weighted C7Fubini Interior
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {s b : ℝ} {k : E → ℝ} {Ω : Set E}

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)

open NonLocalLib.Core.Variational

/-- Solve the symmetric problem in the closed projected-bond graph, then
transport its variational equation to every translated energy test. -/
theorem solve_cone [Nontrivial E] (K : Law s b k) (hΩ : Bornology.IsBounded Ω) :
    ∃ S : Fields E E →L[ℝ] Fields E E, ∀ f : Fields E E, Supported Ω f →
      ∀ u : Fields E E, Dirichlet Ω k f u ↔ u = S f := by
  let d := pairData Ω k
  let B : d.space →L[ℝ] StrongDual ℝ d.space :=
    (1 / 2 : ℝ) • (pivotLoad d.field).comp d.field
  have eq (x y : d.space) : B x y = weak k (d.state x) (d.state y) :=
    (weak_transfer K x y).symm
  obtain ⟨P, hp, est⟩ := K.poincare hΩ
  have good : IsCoercive B := by
    refine ⟨(2 * (P + 1))⁻¹, by positivity, fun x => ?_⟩
    obtain ⟨supp, fin⟩ := K.test.mp (as_test K x)
    have e := est _ supp fin
    rw [← form_transfer K x x, real_inner_self_eq_norm_sq] at e
    change _ ≤ (1 / 2 : ℝ) * ⟪d.field x, d.field x⟫
    rw [mul_assoc, ← sq, d.norm_eq, real_inner_self_eq_norm_sq,
      inv_mul_le_iff₀ (by positivity : 0 < 2 * (P + 1))]
    linarith
  let S := pivotSolution d.state B good
  refine ⟨S, ?_⟩
  intro f hf u
  constructor
  · intro hu
    obtain ⟨x, ex⟩ := as_pair K u hu.2.1
    have e : x = solve B good (pivotLoad d.state f) := by
      apply eq_solve B good
      intro y
      rw [eq, show d.state x = u from ex, hu.2.2 _ (as_test K y), ← L2.inner_def]
      rfl
    rw [← ex, e]
    rfl
  · intro e
    let x := solve B good (pivotLoad d.state f)
    rw [e]
    refine ⟨hf, as_test K x, ?_⟩
    intro v hv
    obtain ⟨y, rfl⟩ := as_pair K v hv
    change weak k (d.state x) (d.state y) = ∫ z, ⟪f z, (d.state y) z⟫
    rw [← eq, ← L2.inner_def]
    exact pivotSolution_apply d.state B good f y

end NonLocalLib.Application.C7
