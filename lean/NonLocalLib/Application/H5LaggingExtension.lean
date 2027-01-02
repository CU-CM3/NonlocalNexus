module

public import NonLocalLib.Application.H5ZeroTail
import Mathlib.Tactic.Measurability

/-!
# H5 · A conservative extension of (3.3)

The original operator and the extension coincide almost surely at every
observed age. At unreachable ages the kernel is a deterministic movement
in the age coordinate, which keeps both boundedness and composition.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set H5 H5RoundTwo ProbabilityTheory
open scoped ENNReal NNReal Classical

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {a s t v : ℝ} {x : X}
    {z : X × ℝ} {A : Action (Phase X)} {L : Family X}
    {f : Payoff X} {C : ℝ} {J : X × ℝ → Flow X}
    {K : JumpLaw X} {du : Measure ℝ≥0}

theorem JumpStarts.filled_operator (h : JumpStarts L J du K) (hc : Canonical A L)
    (hst : s ≤ t) (hf : Measurable (Function.uncurry f)) (hb : ∀ y, |Function.uncurry f y| ≤ C) :
    Measurable (fun y : X × ℝ≥0 => filled K L s t f y.1 y.2) ∧
      ∀ y : X × ℝ≥0, |filled K L s t f y.1 y.2| ≤ C := by
  obtain ⟨hm,hb'⟩ := hc.age_operator h.meas h.marks hst hf hb
  have h1 := (hc.age_operator h.meas h.marks hst (f:=fun _ _ => 1) (C:=1)
    (show Measurable (fun _ : X × ℝ => (1:ℝ)) from measurable_const)
    (by intro y; simp [Function.uncurry])).1
  have hs : MeasurableSet {y : X × ℝ≥0 | supportedAge K s y.1 y.2} := by
    have he : {y : X × ℝ≥0 | supportedAge K s y.1 y.2} =
        {y : X × ℝ≥0 | advance K L s t (fun _ _ => 1) y.1 y.2 = 1} :=
      Set.ext (fun y => (h.ones hc hst y.1 y.2.coe_nonneg).symm)
    rw [he]
    exact h1 (measurableSet_singleton _)
  have hi : Measurable (fun y : X × ℝ≥0 => f y.1 (y.2+(t-s))) :=
    hf.comp (measurable_fst.prodMk (measurable_snd.coe_nnreal_real.add measurable_const))
  refine ⟨hm.ite hs hi,?_⟩
  intro y
  unfold filled
  split
  · exact hb' y
  exact hb (y.1,(y.2:ℝ)+(t-s))

omit [ProperSpace X] [BorelSpace X] in
theorem JumpStarts.filled_ones (h : JumpStarts L J du K) (hc : Canonical A L)
    (hst : s ≤ t) (x : X) (hv : 0 ≤ v) :
    filled K L s t (fun _ _ => 1) x v = 1 := by
  unfold filled
  split
  · exact (h.ones hc hst x hv).mpr ‹_›
  rfl

-- claim: H5-t3-2@2
/-- Theorem 3.2 for the completed zero-tail rule. All nonnegative ages
have a conservative measurable operator. The conditional law uses the
same filtration and the same lagging process as the original formula. -/
theorem conservative_lag [SFinite du] (hc : Canonical A L) (hl : Measurable L) (hm : Marks K)
    (hj : ∀ z Z, MeasurableSet[predictable (filtration L z)] Z → LevySystem (L z) du K Z)
    (hz : z.2 ≤ s) (hst : s ≤ t)
    (hf : Measurable (Function.uncurry f)) (hb : ∀ y, |Function.uncurry f y| ≤ C) :
    (Measurable (fun y : X × ℝ≥0 => filled K L s t f y.1 y.2) ∧
      ∀ y : X × ℝ≥0, |filled K L s t f y.1 y.2| ≤ C) ∧
    (∀ a, a ≤ s → ∀ x v, 0 ≤ v → filled K L a s (filled K L s t f) x v =
      filled K L a t f x v) ∧
    (∀ x v, 0 ≤ v → filled K L s t (fun _ _ => 1) x v = 1) ∧
    (∀ x v, 0 ≤ v → (advance K L s t (fun _ _ => 1) x v = 1 ↔ supportedAge K s x v)) ∧
    (∀ᵐ p ∂L z, Function.uncurry (filled K L s t f) (pair true s p) =
      Function.uncurry (advance K L s t f) (pair true s p)) ∧
    (L z).completion[lags true t f ∘ rawMap (L z) | completeEarly (L z) (filtration L z) s]
      =ᵐ[(L z).completion] (fun q => Function.uncurry (filled K L s t f)
        (pair true s (rawMap (L z) q))) := by
  have hs : ∀ z, RawJumps (filtration L z) (L z) du K := by
    intro z Z hZ
    have := (hc.laws z).prob
    exact (hj z Z hZ).compensates
  have h : JumpStarts L (filtration L) du K := ⟨hc.stopped_data hl,hm,hs⟩
  refine ⟨h.filled_operator hc hst hf hb,fun _ ha x _ hv => h.filled_compose hc ha hst hf hb x hv,
    fun x _ hv => h.filled_ones hc hst x hv,fun x _ hv => h.ones hc hst x hv,
    h.observed hc hz,(h.completed hc hz hst hf hb).trans ?_⟩
  change (fun p => Function.uncurry (advance K L s t f) (pair true s p)) =ᵐ[L z]
    (fun p => Function.uncurry (filled K L s t f) (pair true s p))
  exact (h.observed hc hz (f:=f) (t:=t)).mono fun _ he => he.symm

#print axioms conservative_lag

end NonLocalLib.Application.H5Path
