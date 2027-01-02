module

public import NonLocalLib.Application.P5NavierIdentification
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · The local limit with a normalized unit mass

Mengesha and Du (2014), Section 5, Theorem 5.4. The revised version states the density condition on the Dirichlet domain and uses the fourth moment of the unit-mass profile. Neither compactness of the nonlocal solutions nor uniqueness of the limiting equation is an input.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5.LocalLimit

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open JumpSpace Probe BondHistory RadialMoment Horizon Isotropic NonLocalLib.Core.Directional
open scoped ContDiff
variable {d : ℕ} {Ω U : Set (V d)} {ρ g F : ℝ → ℝ} {δ D M t : ℝ}
    {f : V d → V d} {v : V d → ℝ} {a : V d} {u w : H Ω}
variable {b : H Ω} {l l' : H Ω → ℝ} {r : ℕ → ℝ}

-- claim: P5-result-7@2
/-- For one range of signed couplings, the exact volume equilibria
converge strongly to the unique zero-extension Navier solution along
every vanishing sequence of positive horizons. The local coefficient
is the reciprocal of d(d+2) for total mass one. -/
theorem navier_limit [NeZero d] (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : DensityOn Ω) (hg : Density d g)
    (hpos : ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, 0 < g r) (hm : Shape g)
    (hF : Signed d F) (hs : ∀ r, 1 < r → F r = 0) :
    ∃ t₀ > 0, ∀ t : ℝ, |t| ≤ t₀ → ∀ (b : H Ω) (r : ℕ → ℝ),
    (∀ i, 0 < r i) → (∀ i, r i ≤ 1) → Tendsto r atTop (𝓝 0) →
    ∃ (z : ∀ i, Fiber Ω g (r i)) (u : H Ω),
      (∀ i, VolumeSolution Ω (inset Ω (r i)) (leading d g (r i)) (rescale d F (r i)) t b (z i)) ∧
      (∀ i w, VolumeSolution Ω (inset Ω (r i)) (leading d g (r i)) (rescale d F (r i)) t b w →
        w = z i) ∧ Navier b u ∧ (∀ w, Navier b w → w = u) ∧
      Tendsto (fun i => J Ω _ _ (z i)) atTop (𝓝 u) := by
  obtain ⟨t₀,h₀,ht⟩ := uniform_response hΩ hb hg hF
  refine ⟨t₀,h₀,?_⟩
  intro t h b r hp hl hr
  have path : Path Ω g r := ⟨hΩ,hb,hg,hpos,hp,hl,hr⟩
  choose z he hun hbd using fun i => ht t h (r i) (hp i) (hl i) b
  have hc := path.cluster hm hF hs b z he hbd
  obtain ⟨_,u,_,hu,_⟩ := hc id tendsto_id
  have unique (w : H Ω) (hw : Navier b w) : w = u := hw.unique path hd hu
  exact ⟨z,u,he,hun,hu,unique,hc.tendsto_of_unique u (Navier b)
    (fun _ _ _ hw _ => hw) (fun w _ => unique w)⟩

#print axioms navier_limit

end NonLocalLib.Application.P5.LocalLimit
