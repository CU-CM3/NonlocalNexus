module

public import NonLocalLib.Application.I4OneObservation
public import NonLocalLib.Application.I4Zoom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I4 · Reduction to compactness and boundary continuation

Published Theorem 3. A compact class of normalized blow-ups with
the indicated boundary tests suffices. The density point, the
exceptional-volume estimate, subsequence selection and the vanishing
of the limiting Cauchy data are derived. The compact class and uniqueness
for the degenerate extension still need the PDE estimates.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I4.Exterior

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open FourierTransform TemperedDistribution Real
open scoped SchwartzMap ComplexConjugate ContDiff
open RadialDerivative FractionalObservation I3.Moment I3.Exterior Optimality
variable {n : ℕ} {s : ℝ}
local notation "X" => Space n
variable {U W : Set (Space n)}

/-- Analytic hypotheses local to one center. Bulk, trace and test
pairings have the topologies induced by the compact class. -/
structure ZoomClass (s : ℝ) (u : X → ℂ) (x : X) (Z H Φ : Type)
    [MetricSpace Z] [NormedAddCommGroup H] where
  K : Set Z
  compact : IsCompact K
  bulk : Z → H
  trace : Z → Data X
  flux : Z → Φ → ℂ
  bc : ContinuousOn bulk K
  tc : ContinuousOn trace K
  fc : ∀ φ, ContinuousOn (fun v => flux v φ) K
  boundary : ∀ w ∈ K, trace w = 0 → (∀ φ, flux w φ = 0) → bulk w = 0
  radius : ℕ → ℝ
  limit : Tendsto radius atTop (𝓝[>] 0)
  scalar : ℕ → ℂ
  v : ℕ → Z
  mem : ∀ i, v i ∈ K
  unit : ∀ i, ‖bulk (v i)‖ = 1
  rescale : ∀ i, ∀ᵐ z ∂volume, trace (v i) z = (closedBall (0 : X) 1).indicator
        (fun y => scalar i * u (zoom x (radius i) y)) z
  bound : Φ → ℝ
  robin : ∀ i φ, ‖flux (v i) φ‖ ≤ (radius i) ^ (2*s) * bound φ * ‖trace (v i)‖

-- claim: I4-t3@2
/-- Reduction for the actual weak solution. A nonzero solution cannot
have positive interior zero volume if the normalized compact extension
classes with boundary uniqueness can be built at all interior centers. -/
theorem compact_continuation {q : X → ℝ} (hs : 1 / 4 ≤ s) (ho : IsOpen U)
    {Z H Φ : Type} [MetricSpace Z] [NormedAddCommGroup H]
    (classes : ∀ f u g, Solution s U q f u g → u ≠ 0 →
      ∀ x ∈ U, Nonempty (ZoomClass s (field s u) x Z H Φ)) :
    BulkContinuation s U q := by
  intro f u g ht hp
  by_contra hn
  let E := {x | x ∈ U ∧ field s u x = 0}
  have hm : MeasurableSet E := ho.measurableSet.inter
    (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable measurable_const)
  obtain ⟨x,hx,htr⟩ := density_trace (u := field s u) hm hp fun _ hx => hx.2
  obtain ⟨A⟩ := classes f u g ht hn x hx.1
  obtain ⟨w,hw,ψ,hψ,hlim⟩ := A.compact.tendsto_subseq A.mem
  have h' : Tendsto (A.v ∘ ψ) atTop (𝓝[A.K] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall fun i => A.mem (ψ i)⟩
  have ht' := (A.tc w hw).tendsto.comp h'
  have hr := A.limit.comp hψ.tendsto_atTop
  have hz := htr (A.radius ∘ ψ) hr (A.scalar ∘ ψ) (A.trace ∘ A.v ∘ ψ)
    (A.trace w) (fun i => A.rescale (ψ i)) ht'
  have hg : ∀ φ, A.flux w φ = 0 := by
    intro φ
    have he := ((A.fc φ w hw).tendsto.comp h').norm
    have hpos : 0 < 2*s := by linarith
    have hl := (tendsto_nhds_of_tendsto_nhdsWithin hr).rpow_const (Or.inr hpos.le)
    have hh := le_of_tendsto_of_tendsto' he
      ((hl.mul_const (A.bound φ)).mul ht'.norm) (fun i => A.robin (ψ i) φ)
    simpa [Real.zero_rpow hpos.ne'] using hh
  have he := A.boundary w hw hz hg
  have hlim' := ((A.bc w hw).tendsto.comp h').norm
  simp only [Function.comp_apply,A.unit,he,norm_zero] at hlim'
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim')

#print axioms compact_continuation

end NonLocalLib.Application.I4.Exterior
