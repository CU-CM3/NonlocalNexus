module

public import NonLocalLib.Application.H4UniformGenerator
import Mathlib.Tactic.Ring

/-! The half-order equation as a twice iterated uniform heat generator. -/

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

-- claim: H4-t4-4@2
/-- Both spatial derivatives of the state are uniform derivatives of
ordinary heat orbits. The intermediate value also vanishes at the
boundary. The two independent clocks give the same solution. -/
theorem uniform_square (H : Stable P U (1/2)) :
    let q := k.input.wave H
    let v := k.input.first H
    let w := k.input.second H
    q.state 0 = g ∧ v 0 = y ∧
    Interior ν (1/2) (k.input.data.solution P U) (k.input.data.rate P U (1/2)) ∧
    (∀ z, (∀ n, φ n z = 0) → ∀ r, q.state r z = 0 ∧ v r z = 0) ∧
    (∀ t > 0, UniformGenerator T (q.state t) (v t) ∧ UniformGenerator T (v t) (w t) ∧
      HasDerivAt q.state ((1/√(π*t)) • y + w t) t) ∧
    (∀ u d, Interior ν (1/2) u d → (∀ z, u (0,z) = g z) →
      (∀ r, 0 < r → ∃ x : C(D,ℝ), ∃ a b : Lp ℝ 2 ν,
        (∀ z, x z = u (r,z)) ∧ graph T (embed ν x) a ∧ graph T a b ∧
        ∀ᵐ z ∂ν, b z = d (r,z)-(1/√(π*r))*y z) →
      ∀ t > 0, ∀ z, u (t,z) = q.state t z) ∧
    ∀ z : D, ∀ X : Ξ × ℝ → D, ∀ τ : Ξ → ℝ,
      Ordinary T g R X τ z → Measurable X → Measurable τ →
      ∀ t > 0, ∀ Y : W → ℝ, Measurable Y → Q.map Y = gaussianReal 0 (2*t).toNNReal →
        q.state t z = (∫ p : Ξ × Ω, killed X τ g (p.1,inverse (U p.2) t) ∂R.prod P) ∧
        q.state t z = (∫ p : Ξ × W, killed X τ g (p.1,|Y p.2|) ∂R.prod Q) := by
  intro q v w
  refine ⟨k.input.initial H,k.input.applied_initial H,k.input.interior H,
    ?_,?_,fun _ _ h hz he _ ht => k.unique_fourth H h hz he ht,?_⟩
  · intro z hz r
    exact k.input.data.trace H (z:=z) (fun n => by rw [contribution,hz n,mul_zero]) r
  · intro t ht
    obtain ⟨_,_,h₁,h₂,hv,_⟩ := k.square H ht
    refine ⟨k.upgrade h₁ (k.input.data.first_cont H t) ?_,
      k.upgrade h₂ (k.input.data.second_cont H t) ?_,hv⟩
    · intro n z
      rw [k.input.data.first_at H t n z,contribution,k.input.first_test H t n,
        k.input.state_test H t n]
      ring
    intro n z
    rw [k.input.data.second_at H ht n z,contribution,k.input.second_test H ht n,
      k.input.state_test H t n]
    ring
  intro z X τ hp hx hτ t ht Y hm hy
  exact k.brownian H ht hp hx hτ hm hy

#print axioms uniform_square

end HeatData
end Unique
end NonLocalLib.Application.H4.Fifth
