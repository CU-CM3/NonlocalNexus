module

public import NonLocalLib.Application.H4UniformCaputo
public import NonLocalLib.Application.H4UniformSquare
public import NonLocalLib.Application.H4FifthBrownianAll
public import NonLocalLib.Application.H4FifthFormula
import Mathlib.Tactic.Ring

/-! Identify the supremum norm derivative with the actual killed transition at each starting point. -/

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

/-- At time zero return the continuous initial value. At positive times
use the expectation for the ordinary killed spatial process. -/
def transitionValue (R : Measure Ξ) (X : Ξ × ℝ → D) (τ : Ξ → ℝ) (z : D)
    (f : C(D,ℝ)) (r : ℝ) := if 0 < r then heat R X τ f r else f z

omit [SecondCountableTopology D] [IsProbabilityMeasure R] in
-- claim: H4-t3-1@2
/-- A uniform graph derivative is a derivative of the physical killed
transition, including at boundary starts for zero-boundary data. -/
theorem UniformGenerator.transition {x v : C(D,ℝ)} (h : UniformGenerator T x v)
    (hp : Ordinary T x R X τ z) :
    HasDerivWithinAt (transitionValue R X τ z x) (v z) (Ici 0) 0 := by
  obtain ⟨F,h0,hd,he⟩ := h
  have H := (ContinuousMap.evalCLM ℝ z).hasFDerivAt.comp_hasDerivWithinAt 0 hd
  apply H.congr_of_mem _ self_mem_Ici
  intro r hr
  change transitionValue R X τ z x r = F r z
  rcases (show 0 ≤ r from hr).eq_or_lt with h0'|h'
  · rw [← h0',transitionValue,ite_eq_right (lt_irrefl _),h0]
  obtain ⟨w,hw,hg⟩ := hp r h'
  have heq : w = F r := ContinuousMap.toLp_injective (p:=2) (μ:=ν) (𝕜:=ℝ)
    (hg.trans (he r h'.le).symm)
  rw [transitionValue,ite_eq_left h',hw,heq]

namespace HeatData
variable (k : HeatData T B φ μ g y)
include k

-- claim: H4-t3-1@2
/-- The equation uses the derivative of the ordinary killed heat payoff
at each point. The solution is also the inverse-clock average and is
unique even among competitors with only a spatial L² graph identity. -/
theorem killed_caputo (H : Stable P U β) :
    let q := k.input.wave H
    let v := k.input.first H
    q.state 0 = g ∧
    Interior ν β (k.input.data.solution P U) (k.input.data.rate P U β) ∧
    (∀ z, (∀ n, φ n z = 0) → ∀ r, q.state r z = 0) ∧
    (∀ t > 0, UniformGenerator T (q.state t) (v t) ∧
      HasDerivAt q.state (q.velocity t) t ∧ conv (kernel β) q.velocity t = v t) ∧
    (∀ u d, Interior ν β u d → (∀ z, u (0,z) = g z) →
      (∀ r, 0 < r → ∃ x : C(D,ℝ), ∃ v : Lp ℝ 2 ν,
        (∀ z, x z = u (r,z)) ∧ graph T (embed ν x) v ∧
        ∀ᵐ z ∂ν, v z = conv (kernel β) (fun w => d (w,z)) r) →
      ∀ t > 0, ∀ z, u (t,z) = q.state t z) ∧
    ∀ z : D, ∀ X : Ξ × ℝ → D, ∀ τ : Ξ → ℝ,
      (∀ f, Ordinary T f R X τ z) → Measurable X → Measurable τ →
      ∀ t > 0, HasDerivWithinAt (transitionValue R X τ z (q.state t))
        (conv (kernel β) (fun r => k.input.data.rate P U β (r,z)) t) (Ici 0) 0 ∧
      q.state t z = (∫ p : Ξ × Ω, killed X τ g (p.1,inverse (U p.2) t) ∂R.prod P) ∧
      q.state t z = (∫ r, NonLocalLib.Application.H4.heat R X τ g r ∂P.map (fun ω => inverse (U ω) t)) := by
  intro q v
  obtain ⟨_,h0,_,hi,hb,ha,hu,hp⟩ := k.uniform_caputo (R:=R) H
  refine ⟨h0,hi,fun z hz r => (hb z hz r).1,?_,hu,?_⟩
  · intro t ht
    obtain ⟨hd,hg,hv,_⟩ := ha t ht
    exact ⟨hg,hd,hv⟩
  intro z X τ hor hx hτ t ht
  have he := hp z X τ (hor g) hx hτ t ht
  refine ⟨?_,he,he.trans ?_⟩
  · rw [((ha t ht).2.2.2 z).2]
    exact (ha t ht).2.1.transition (hor _)
  exact NonLocalLib.Core.RandomTime.mix_integral R P (killed_measurable hx hτ g.continuous.measurable)
    (H.meas t) (killed_bound (fun w => g.norm_coe_le_norm w))

#print axioms killed_caputo

end HeatData

namespace UniformGenerator
#print axioms transition
end UniformGenerator

end Unique
end NonLocalLib.Application.H4.Fifth
