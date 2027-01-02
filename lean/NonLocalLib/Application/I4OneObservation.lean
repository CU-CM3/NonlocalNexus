module

public import NonLocalLib.Application.I4FifthClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I4 · State reconstruction and two coefficient readouts

Published Theorem 1, steps (1)–(4). For continuous coefficients take
local weighted averages. For measurable coefficients use the quotient
only with the positive-measure continuation premise explicitly supplied.
The regularizer always acts on the correction in the interior trial space.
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

/-- Regularized correction computed from the prescribed exterior
datum and a single observation of the unknown whole-space state. -/
def Shift (s : ℝ) (U V : Set X) (f u : Data X) (a : ℝ) (z : space s U) : ℝ :=
  ‖observe s V z - (observe s V u - observe s V f)‖ ^ 2 + a * ‖z‖ ^ 2

def Recovers (s : ℝ) (U V : Set X) (f u : Data X) : Prop :=
  (∀ a > 0, ∃! w, IsMinOn (Shift s U V f u a) univ w) ∧
  (∀ w : ℝ → space s U, (∀ a > 0, IsMinOn (Shift s U V f u a) univ (w a)) →
    Tendsto (fun a => (w a : Data X) + f) (𝓝[>] 0) (𝓝 u))

theorem recovers [NeZero n] (hs : 0 < s) (hl : s < 1)
    {V : Set X} (he : Disjoint U V) (hv : IsOpen V) (hne : V.Nonempty)
    {f u : Data X} (ht : Trace s U u f) : Recovers s U V f u := by
  refine ⟨fun a ha => ?_,recover_state hs hl hv hne he ht⟩
  have h : Shift s U V f u a = objective s U V (u - f) a := by
    funext z
    simp only [Shift,objective,map_sub]
  rw [h]
  exact unique_minimum s U V (u - f) ha

-- claim: I4-t1@2
/-- Continuous branch. A single measurement gives the strong limit of
the lifted minimizers and recovers the potential at every interior point,
including points at which the state might vanish. -/
theorem continuous_readout [NeZero n] (hs : 0 < s) (hl : s < 1) (ho : IsOpen U)
    (hu : Bornology.IsBounded U) {q : X → ℝ} (hc : ContinuousOn q (closure U))
    (unique : ∀ u g, Solution s U q 0 u g → u = 0)
    {V : Set X} (hd : Disjoint U W) (he : Disjoint U V) (hv : IsOpen V)
    (hne : V.Nonempty) (f : space s W) (hf : (f : Data X) ≠ 0) :
    ∃ u g, Solution s U q f u g ∧ Recovers s U V f u ∧
    (∀ p : X → ℝ, ContinuousOn p U → ∀ v k : Data X, Solution s U p f v k →
      observe s V u = observe s V v → u = v ∧ EqOn q p U) ∧
    (∀ k : Data X, (∀ φ : 𝓢(X,ℂ), Test U φ → Pair k φ = -realize (-s) (laplace s u) φ) →
      ∀ x ∈ U, Tendsto (fun r => average s u k (ball x r)) (𝓝[>] 0) (𝓝 (q x))) := by
  obtain ⟨u,g,ht,hi,hr⟩ := from_closed_domain hs hl ho hu hc unique hd he hv hne f hf
  exact ⟨u,g,ht,recovers hs hl he hv hne ht.trace,hi,hr⟩

#print axioms continuous_readout

/-- A separate input for the measurable branch. -/
def BulkContinuation (s : ℝ) (U : Set X) (q : X → ℝ) : Prop :=
  ∀ f u g, Solution s U q f u g →
    0 < volume {x | x ∈ U ∧ field s u x = 0} → u = 0

theorem divide_load {q : X → ℝ} {f u k : Data X}
    (hk : Solution s U q f u k) (hn : ∀ᵐ x ∂volume, x ∈ U → field s u x ≠ 0) :
    ∀ᵐ x ∂volume, x ∈ U → k x / field s u x = (q x : ℂ) := by
  filter_upwards [hk.load,hn] with x hx ne h
  rw [hx h,Complex.real_smul, mul_div_cancel_right₀ _ (ne h)]

-- claim: I4-t1@2
/-- With positive-measure continuation, any weak negative Laplace
load gives the same almost everywhere quotient. Only the first
potential needs the continuation assumption for uniqueness. -/
theorem bounded_readout [NeZero n] (hs : 1 / 4 ≤ s) (hl : s < 1) (ho : IsOpen U)
    (hu : Bornology.IsBounded U) {q : X → ℝ} {m : ℝ}
    (hq : L2Multiplier.Bound m (fun x => (q x : ℂ)))
    (unique : ∀ u g, Solution s U q 0 u g → u = 0)
    (continuation : BulkContinuation s U q)
    {V : Set X} (hd : Disjoint U W) (he : Disjoint U V) (hv : IsOpen V)
    (hne : V.Nonempty) (f : space s W) (hf : (f : Data X) ≠ 0) :
    ∃ u g, Solution s U q f u g ∧ Recovers s U V f u ∧
    (∀ᵐ x ∂volume, x ∈ U → field s u x ≠ 0) ∧
    (∀ k : Data X, (∀ φ : 𝓢(X,ℂ), Test U φ → Pair k φ = -realize (-s) (laplace s u) φ) →
      ∀ᵐ x ∂volume, x ∈ U → k x / field s u x = (q x : ℂ)) ∧
    (∀ (p : X → ℝ) (v k : Data X), Solution s U p f v k →
      observe s V u = observe s V v → u = v ∧ (∀ᵐ x ∂volume, x ∈ U → q x = p x)) := by
  have hp : 0 < s := by linarith
  obtain ⟨u,g,ht⟩ := forward hp hl ho hu hq unique f
  have hnu := nontrivial_state hp.le hd f.property hf ht.trace
  have hm : volume {x | x ∈ U ∧ field s u x = 0} = 0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt fun h => hnu (continuation _ _ _ ht h))
  have hn : ∀ᵐ x ∂volume, x ∈ U → field s u x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_forall, not_not, exists_prop] using hm
  have hr : ∀ k : Data X, (∀ φ : 𝓢(X,ℂ), Test U φ → Pair k φ = -realize (-s) (laplace s u) φ) →
      ∀ᵐ x ∂volume, x ∈ U → k x / field s u x = (q x : ℂ) := by
    intro k hk
    have hkg := recover_load (g:=k) (k:=g) ho fun φ h => (hk φ h).trans (ht.equation φ h).symm
    filter_upwards [hkg,divide_load ht hn] with x he' hq' hx
    rw [he' hx,hq' hx]
  refine ⟨u,g,ht,recovers hp hl he hv hne ht.trace,hn,hr,?_⟩
  intro p v k hk he'
  have huv := same_state hp hl hv hne he ht.trace hk.trace he'
  subst v
  refine ⟨rfl,?_⟩
  filter_upwards [hr k hk.equation,divide_load hk hn] with x hx hy hz
  exact Complex.ofReal_injective ((hx hz).symm.trans (hy hz))

#print axioms bounded_readout

end NonLocalLib.Application.I4.Exterior
