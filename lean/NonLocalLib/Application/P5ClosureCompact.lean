module

public import NonLocalLib.Application.P5State
public import NonLocalLib.Application.P5ProfileSupport
public import NonLocalLib.Core.CompactPairing

/-!
# P5 · Compact embedding of the smooth test closure

Mengesha and Du (2014), pp. 167 and 170. The kernel itself is
nonincreasing on the positive axis in Lemma 2.11. The denominator
in (2.5) uses the second moment. Its strict positivity is proved
before the density limit is used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

open BondMinimum SignedEquilibrium

-- claim: P5-result-5@2
/-- Lemma 2.11. The displacement map on the graph closure (2.4) is a
compact operator. Every bounded sequence there has an L²-convergent
subsequence. Topological support and monotonicity make the denominator
in (2.5) positive at every positive radius. -/
theorem compact_test_closure [NeZero d] (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsCompact (closure U)) (hi : closure U ⊆ Ω)
    (hme : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hm : LocallyIntegrable (fun z : V d => ‖z‖ ^ 2 * ρ ‖z‖) volume)
    {σ : ℝ} (hσ : 0 < σ) (hs : Ioo 0 σ ⊆ tsupport ρ)
    (h : AntitoneOn ρ (Ioi 0))
    (hr : Tendsto (fun ε : ℝ => ε ^ 2 /
      (∫ z in ball (0 : V d) ε, ‖z‖ ^ 2 * ρ ‖z‖)) (𝓝[>] 0) (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → 0 < ∫ z in ball (0 : V d) ε, ‖z‖ ^ 2 * ρ ‖z‖) ∧
    IsCompactOperator (J Ω U ρ) ∧
    ∀ (v : ℕ → State Ω U ρ) {M : ℝ}, (∀ n, ‖v n‖ ≤ M) →
      ∃ f : H Ω, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => J Ω U ρ (v (φ n))) atTop (𝓝 f) := by
  have mass : PositiveMass d ρ := interior_mass hp h hσ hs
  have pos (ε : ℝ) (he : 0 < ε) :
      0 < ∫ z in ball (0 : V d) ε, ‖z‖ ^ 2 * ρ ‖z‖ := by
    rw [← innerMoment_eq]
    exact innerMoment_pos hp hm (mass ε he)
  have emb : CompactThrough (J Ω U ρ) := by
    intro v M hv
    let w : ℕ → admissible Ω U ρ := v
    exact compact_embedding hΩ hb hc hi hme hp hm mass hr
      (fun n => (w n).val) (fun n => stays (w n)) hv
  exact ⟨pos,compact_through emb,emb⟩

#print axioms compact_test_closure

end NonLocalLib.Application.P5
