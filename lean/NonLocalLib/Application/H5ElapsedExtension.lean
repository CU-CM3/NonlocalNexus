module

public import NonLocalLib.Application.H5LaggingExtension
public import NonLocalLib.Application.H5ClockAdmissible
public import NonLocalLib.Application.H5PathGraphCore
public import NonLocalLib.Application.H5PathHomogeneous

/-!
# H5 · Time homogeneity with a generator core

Only the differential formula on a translation-stable graph core
is required for additivity. The same elapsed-time reduction extends
to the deterministic convention at ages with a vanishing tail.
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

def fullAge (L : Family X) (M : X → Measure (X × ℝ)) (d : ℝ)
    (f : Payoff X) (x : X) (v : ℝ) :=
  if v = 0 ∨ 0 < M x (tail v) then ageP L M d f x v else f x (v+d)

theorem filled_elapsed (hc : Canonical A L) (ha : Additive A)
    (hf : Measurable (Function.uncurry f)) (M : X → Measure (X × ℝ)) (s t : ℝ) :
    filled (clockK M) L s t f = fullAge L M (t-s) f := by
  funext x v
  have h : advance (clockK M) L s t f x v = ageP L M (t-s) f x v :=
    hc.lag ha hf M s t x v
  rw [filled,h,fullAge]
  split <;> rename_i hval
  · exact (ite_eq_left (show v = 0 ∨ 0 < M x (tail v) from hval)).symm
  exact (ite_eq_right (show ¬(v = 0 ∨ 0 < M x (tail v)) from hval)).symm

variable [NormedSpace ℝ X] {d : ℕ} {F : Coefficients X d} {D : Set (Phase X)}

-- claim: H5-t4-1@2
/-- A translation-stable core gives homogeneous conditional transitions
for both augmented pairs. Formula (4.2) is unchanged at positive tails
and extended by deterministic aging elsewhere. No all-state mass
assumption for the original lagging formula is used. -/
theorem homogeneous_pairs [SFinite du] (hc : Canonical A L)
    (hg : GraphCore A F D) (hl : Measurable L) (hm : Marks (clockK F.K))
    (hj : ∀ z Z, MeasurableSet[predictable (filtration L z)] Z →
      LevySystem (L z) du (clockK F.K) Z) :
    Predictions L F.K ∧
    ∀ f : Payoff X, Measurable (Function.uncurry f) → ∀ C : ℝ,
      (∀ y, |Function.uncurry f y| ≤ C) → ∀ s t : ℝ, s ≤ t →
      (∀ x r, 0 ≤ r → residual (start L false) s t f x r =
        if t-s < r then f x (r-(t-s)) else fresh L false (t-s-r) f x) ∧
      filled (clockK F.K) L s t f = fullAge L F.K (t-s) f ∧
      (∀ x, fullAge L F.K (t-s) f x 0 = fresh L true (t-s) f x) ∧
      (∀ x v, 0 < v → 0 < F.K x (tail v) →
        fullAge L F.K (t-s) f x v =
          f x (v+(t-s)) * (atAge (F.K x) v).real (tail (v+(t-s))) +
          ∫ q in tail v \ tail (v+(t-s)),
            fresh L true (v+(t-s)-q.2) f (x+q.1) ∂atAge (F.K x) v) ∧
      (∀ x v, 0 < v → F.K x (tail v) = 0 →
        fullAge L F.K (t-s) f x v = f x (v+(t-s))) ∧
      ∀ z, z.2 ≤ s →
        (L z).completion[lags true t f ∘ rawMap (L z) | completeEarly (L z) (filtration L z) s]
          =ᵐ[(L z).completion] (fun q => Function.uncurry (fullAge L F.K (t-s) f)
            (pair true s (rawMap (L z) q))) := by
  have hs : ∀ z, RawJumps (filtration L z) (L z) du (clockK F.K) := by
    intro z Z hZ
    have := (hc.laws z).prob
    exact (hj z Z hZ).compensates
  have h : JumpStarts L (filtration L) du (clockK F.K) := ⟨hc.stopped_data hl,hm,hs⟩
  have ha := hg.additive
  have hp := predictions_of_additive hc ha h
  refine ⟨hp,?_⟩
  intro f hf C hb s t hst
  have ht := filled_elapsed hc ha hf F.K s t
  refine ⟨fun x r _ => hc.residual ha hf s t x r,ht,?_,?_,?_,?_⟩
  · intro x
    simp [fullAge,ageP,H5.lagging]
  · intro x v hv hv'
    rw [fullAge,ite_eq_left (Or.inr hv')]
    exact hp.split f hf C hb _ (sub_nonneg.mpr hst) x v hv
  · intro x v hv hv'
    simp [fullAge,hv.ne',hv']
  intro z hz
  rw [← ht]
  exact (conservative_lag hc hl hm hj hz hst hf hb).2.2.2.2.2

#print axioms homogeneous_pairs

end NonLocalLib.Application.H5Path
