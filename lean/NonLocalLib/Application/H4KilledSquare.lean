module

public import NonLocalLib.Application.H4KilledCaputo
public import NonLocalLib.Application.H4UniformSquare
public import NonLocalLib.Application.H4FifthBrownianAll
public import NonLocalLib.Application.H4FifthFormula
import Mathlib.Tactic.Ring

/-! Half-order and twice-iterated killed transitions give the same solution. -/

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

-- claim: H4-t4-1@2
/-- The first killed heat derivative agrees with the half derivative.
The next one gives the fourth-order equation with the initial source.
Both boundary conditions and both killed expectations hold together. -/
theorem killed_square (H : Stable P U (1/2)) :
    let q := k.input.wave H
    let v := k.input.first H
    let w := k.input.second H
    q.state 0 = g ∧ v 0 = y ∧
    Interior ν (1/2) (k.input.data.solution P U) (k.input.data.rate P U (1/2)) ∧
    (∀ z, (∀ n, φ n z = 0) → ∀ r, q.state r z = 0 ∧ v r z = 0) ∧
    (∀ t > 0, UniformGenerator T (q.state t) (v t) ∧ UniformGenerator T (v t) (w t) ∧
      conv (kernel (1/2)) q.velocity t = v t ∧
      HasDerivAt q.state ((1/√(π*t)) • y + w t) t) ∧
    (∀ u d, Interior ν (1/2) u d → (∀ z, u (0,z) = g z) →
      (∀ r, 0 < r → ∃ x : C(D,ℝ), ∃ a b : Lp ℝ 2 ν,
        (∀ z, x z = u (r,z)) ∧ graph T (embed ν x) a ∧ graph T a b ∧
        ∀ᵐ z ∂ν, b z = d (r,z)-(1/√(π*r))*y z) →
      ∀ t > 0, ∀ z, u (t,z) = q.state t z) ∧
    ∀ z : D, ∀ X : Ξ × ℝ → D, ∀ τ : Ξ → ℝ,
      (∀ f, Ordinary T f R X τ z) → Measurable X → Measurable τ →
      ∀ t > 0,
        HasDerivWithinAt (transitionValue R X τ z (q.state t)) (v t z) (Ici 0) 0 ∧
        HasDerivWithinAt (transitionValue R X τ z (v t)) (w t z) (Ici 0) 0 ∧
        ∀ Y : W → ℝ, Measurable Y → Q.map Y = gaussianReal 0 (2*t).toNNReal →
          q.state t z = (∫ p : Ξ × Ω, killed X τ g (p.1,inverse (U p.2) t) ∂R.prod P) ∧
          q.state t z = (∫ p : Ξ × W, killed X τ g (p.1,|Y p.2|) ∂R.prod Q) := by
  intro q v w
  obtain ⟨h0,hv,hi,hb,hs,hu,hp⟩ := k.uniform_square (R:=R) (Q:=Q) H
  obtain ⟨_,_,_,_,_,ha,_,_⟩ := k.uniform_caputo (R:=R) H
  refine ⟨h0,hv,hi,hb,?_,hu,?_⟩
  · intro t ht
    obtain ⟨h₁,h₂,hd⟩ := hs t ht
    exact ⟨h₁,h₂,(ha t ht).2.2.1,hd⟩
  intro z X τ hor hx hτ t ht
  obtain ⟨h₁,h₂,_⟩ := hs t ht
  exact ⟨h₁.transition (hor _),h₂.transition (hor _),hp z X τ (hor _) hx hτ t ht⟩

#print axioms killed_square

end HeatData
end Unique
end NonLocalLib.Application.H4.Fifth
