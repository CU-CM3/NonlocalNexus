module

public import NonLocalLib.Application.B2GeometricProblems
public import NonLocalLib.Core.CouplingCells

/-!
# B2 · A cell criterion for heterogeneous horizons

A cell may use a different parent, diameter and mass at every depth.
The budget on entering a cell is a scalar inequality. The bond test
can be made on one cell at a time using submeasures with no overlap
in the first coordinate.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B2

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {r : E → ℝ} {q : E → ℝ → ℝ} {δ : ℝ}

open Coupling

-- claim: B2-result-1@3
/-- A countable decomposition suffices if the parent inflow contracts
away from the root, and the local directed products have uniformly
bounded cost against disjoint portions of the physical bond measure. -/
theorem cell_transport {ι : Type*} [Countable ι] [DecidableEq ι]
    (P : ι → Measure E) [∀ i, IsProbabilityMeasure (P i)]
    (m : ι → ℝ) (p : ι → ι) (o : ι) (ho : 0 < m o) (hroot : p o = o)
    (hm : reg Ω = mixture P m)
    {ρ b C : ℝ} (hr : 0 ≤ ρ) (hr' : ρ < 1) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (budget : ∀ j, inflow m p j ≤ ENNReal.ofReal ρ * ENNReal.ofReal (m j) +
      (if j = o then ENNReal.ofReal b else 0))
    (W : ι → Measure (E × E)) (dom : Measure.sum W ≤ bonds Ω q)
    (cost : ∀ i, ENNReal.ofReal (m i) • (P i).prod (P (p i)) ≤ ENNReal.ofReal C • W i) :
    Nonempty (Drift (reg Ω) (P o) (upstream P m p) (bonds Ω q)) := by
  have hle : upstream P m p ≤ ENNReal.ofReal C • bonds Ω q := by
    apply Measure.le_iff.mpr
    intro s _
    rw [upstream,Measure.sum_apply_of_countable]
    refine (tsum_le_tsum (fun i => cost i s)).trans ?_
    simp only [smul_apply,smul_eq_mul,ENNReal.tsum_mul_left]
    have hs := dom s
    rw [Measure.sum_apply_of_countable] at hs
    exact mul_le_mul_right hs _
  rw [hm]
  exact ⟨cellDrift P m p o ho hroot hr hr' hb hC budget hle⟩

-- claim: B2-result-1@3
/-- A continuous scalar trace detecting constants and killing compact
tests is enough for exclusion. No trace target norm is prescribed. -/
theorem detects_constants [IsFiniteMeasure (reg Ω)]
    (T : StrongDual ℝ (State Ω q)) (hT : T (unitState Ω q) ≠ 0)
    (h0 : ∀ v ∈ compactStates Ω q, T v = 0) :
    unitState Ω q ∉ variationD Ω q := by
  have hsub : Submodule.span ℝ (compactStates Ω q) ≤ T.ker :=
    Submodule.span_le.mpr (fun v hv => h0 v hv)
  have hcl : variationD Ω q ≤ T.ker :=
    Submodule.topologicalClosure_minimal _ hsub T.isClosed_ker
  exact fun hv => hT (hcl hv)

#print axioms cell_transport
#print axioms detects_constants

end NonLocalLib.Application.B2
