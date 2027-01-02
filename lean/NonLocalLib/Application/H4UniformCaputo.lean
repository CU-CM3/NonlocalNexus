module

public import NonLocalLib.Application.H4UniformGenerator
import Mathlib.Tactic.Ring

/-! Caputo problem for the uniform heat generator on the whole spatial domain. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Core.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β t : ℝ}
open Real Modes
namespace Unique
variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D]
    {ν : Measure D} [IsFiniteMeasure ν]
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)} {φ : ℕ → C(D,ℝ)}
    {u d : ℝ × D → ℝ} {μ : ℕ → ℝ}
    {g y : C(D,ℝ)} {T : ℝ → Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν}

variable [SecondCountableTopology D] [ν.IsOpenPosMeasure]
    {Ξ W : Type*} [MeasurableSpace Ξ] [MeasurableSpace W]
    {R : Measure Ξ} [IsProbabilityMeasure R] {Q : Measure W} [IsProbabilityMeasure Q]
    {X : Ξ × ℝ → D} {τ : Ξ → ℝ} {Y : W → ℝ} {z : D}
open ProbabilityTheory
namespace HeatData
variable (k : HeatData T B φ μ g y)
include k

-- claim: H4-t3-6@2
/-- The assumption on the ordinary generator of the initial datum
also gives its derivative in the uniform norm. -/
theorem uniform_initial : UniformGenerator T g y := by
  apply k.upgrade k.initial k.input.data.field_cont
  intro n z
  change -μ n * (coefficient B n g * φ n z) = _
  rw [k.input.generator n,mul_assoc]

-- claim: H4-t3-6@2
/-- The initial pair and the Caputo relation hold in the supremum norm.
Uniqueness holds even for competitors with only an L² graph value.
The process input only uses deterministic positive times. -/
theorem uniform_caputo (H : Stable P U β) :
    let q := k.input.wave H
    let v := k.input.first H
    UniformGenerator T g y ∧ q.state 0 = g ∧ v 0 = y ∧
    Interior ν β (k.input.data.solution P U) (k.input.data.rate P U β) ∧
    (∀ z, (∀ n, φ n z = 0) → ∀ r, q.state r z = 0 ∧ v r z = 0) ∧
    (∀ t > 0, HasDerivAt q.state (q.velocity t) t ∧
      UniformGenerator T (q.state t) (v t) ∧ conv (kernel β) q.velocity t = v t ∧
      ∀ z, IntervalIntegrable (fun r => kernel β r • k.input.data.rate P U β (t-r,z)) volume 0 t ∧
        conv (kernel β) (fun r => k.input.data.rate P U β (r,z)) t = v t z) ∧
    (∀ u d, Interior ν β u d → (∀ z, u (0,z) = g z) →
      (∀ r, 0 < r → ∃ x : C(D,ℝ), ∃ v : Lp ℝ 2 ν,
        (∀ z, x z = u (r,z)) ∧ graph T (embed ν x) v ∧
        ∀ᵐ z ∂ν, v z = conv (kernel β) (fun w => d (w,z)) r) →
      ∀ t > 0, ∀ z, u (t,z) = q.state t z) ∧
    ∀ z : D, ∀ X : Ξ × ℝ → D, ∀ τ : Ξ → ℝ,
      Ordinary T g R X τ z → Measurable X → Measurable τ →
      ∀ t > 0, q.state t z = ∫ p : Ξ × Ω, killed X τ g (p.1,inverse (U p.2) t) ∂R.prod P := by
  intro q v
  refine ⟨k.uniform_initial,k.input.initial H,k.input.applied_initial H,k.input.interior H,
    ?_,?_,fun _ _ h hz he _ ht => k.unique_fractional H h hz he ht,?_⟩
  · intro z hz r
    exact k.input.data.trace H (z:=z) (fun n => by rw [contribution,hz n,mul_zero]) r
  · intro t ht
    refine ⟨(q.time H.order.1).derivative t ht,?_,?_,fun z => k.input.data.caputo H z ht⟩
    · apply k.upgrade ((k.spatial _ _).mpr (k.input.first_test H t)) (k.input.data.first_cont H t)
      intro n z
      rw [k.input.data.first_at H t n z,contribution,k.input.first_test H t n,
        k.input.state_test H t n]
      ring
    ext z
    rw [q.caputo_at H.order ht]
    exact (k.input.data.caputo H z ht).2
  intro z X τ hp hx hτ t ht
  exact (k.fractional H ht hp hx hτ).2.2.2

#print axioms uniform_initial
#print axioms uniform_caputo

end HeatData
end Unique
end NonLocalLib.Application.H4.Fifth
