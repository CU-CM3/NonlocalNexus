module

public import NonLocalLib.Core.FiniteObservation
public import NonLocalLib.Application.I3FifthEssential

/-! Runge approximation with simultaneous finite dimensional interpolation. -/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Application.I3.Exterior
open NonLocalLib.Core RadialDerivative FractionalObservation Moment

variable {n : ℕ} {s : ℝ}
local notation "X" => Space n
variable {U W : Set (Space n)}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]

theorem exact_patch (A : Data X →L[ℂ] G) [NeZero n] {Q : Data X →L[ℂ] Data X}
    (b : Function.Bijective (dirichlet s U Q)) (hs : 0 < s) (hl : s < 1)
    (ho : IsOpen U) {V : Set X} (hv : IsOpen V) (hi : U ⊆ V)
    (hne : (V \ closure U).Nonempty)
    (x : Data X) (hx : ∀ᵐ z, z ∉ U → x z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Data X, (∀ᵐ z, z ∉ V → field s y z = 0) ∧ interior s U Q y = 0 ∧
      A (restrictField s U y) = A x ∧ ‖restrictField s U y - x‖ < ε := by
  let W := V \ closure U
  have hw : IsOpen W := hv.sdiff isClosed_closure
  have hd : Disjoint U W := Set.disjoint_left.mpr fun _ hz hz' => hz'.2 (subset_closure hz)
  let T := (restrictField s U).comp (extension W b)
  obtain ⟨f,hA,he⟩ := FiniteObservation.interpolate T.toLinearMap A
    (density b hs hl ho hw hne hd x hx) hε
  refine ⟨extension W b f,?_,solves b f,hA,?_⟩
  · let v := solver b (interior s U Q f)
    rw [extension_eq,map_sub]
    filter_upwards [Lp.coeFn_sub (field s f) (field s v),
      support_field hs.le hw.measurableSet f,support_field hs.le ho.measurableSet v]
      with z hc h₁ h₂ hz
    change (field s (f : Data X) - field s (v : Data X) : Data X) z = 0
    rw [hc,Pi.sub_apply,h₁ (fun h => hz h.1),h₂ (fun h => hz (hi h)),sub_self]
  exact he

-- claim: I3-t1-3@2
/-- The restrictions approximate the zero-extended target while matching
any prescribed finite family of continuous linear measurements exactly. -/
theorem exact_observations (A : Data X →L[ℂ] G) [NeZero n] (hs : 0 < s) (hl : s < 1)
    (ho : IsOpen U) (hu : Bornology.IsBounded U) {V : Set X}
    (hv : IsOpen V) (hi : U ⊆ V) (hne : (V \ closure U).Nonempty)
    {q : X → ℂ} (he : MemLp q ⊤ (volume.restrict U))
    (unique : ∀ u : space s U, ∀ g : Data X,
      (∀ᵐ z, z ∈ U → g z = q z * field s u z) →
      (∀ φ : 𝓢(X,ℂ), Test U φ →
        Lp.toTemperedDistribution g φ = -realize (-s) (laplace s u) φ) → u = 0)
    (x : Data X) (hx : ∀ᵐ z, z ∉ U → x z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ y g : Data X, (∀ᵐ z, z ∉ V → field s y z = 0) ∧
      (∀ᵐ z, z ∈ U → g z = q z * field s y z) ∧
      (∀ φ : 𝓢(X,ℂ), Test U φ →
        Lp.toTemperedDistribution g φ = -realize (-s) (laplace s y) φ) ∧
      A (restrictField s U y) = A x ∧ ‖restrictField s U y - x‖ < ε := by
  obtain ⟨r,⟨m,hr⟩,heq⟩ := representative ho he
  have hzero (u : space s U) (hp : ∀ φ : 𝓢(X,ℂ), Test U φ →
      Lp.toTemperedDistribution (L2Multiplier.op volume m r (field s u)) φ =
        -realize (-s) (laplace s u) φ) : u = 0 := by
    refine unique u _ ?_ hp
    filter_upwards [hr.apply_ae (field s u),heq] with z hz hz' h
    rw [hz,hz' h]
  let Q := L2Multiplier.op (volume : Measure X) m r
  have b : Function.Bijective (dirichlet s U Q) :=
    solvable_by_tests hs hl ho.measurableSet (hu.measure_lt_top (μ := volume)).ne hzero
  obtain ⟨y,hy,hsol,hA,hlt⟩ := exact_patch A b hs hl ho hv hi hne x hx hε
  refine ⟨y,Q (restrictField s U y),hy,?_,fun _ h =>
    test_equation hs.le ho.measurableSet hsol h,hA,hlt⟩
  filter_upwards [hr.apply_ae (restrictField s U y),cut_ae ho.measurableSet (field s y),
    heq] with z hz he' hz' hu'
  change Q (restrictField s U y) z = r z * restrictField s U y z at hz
  change restrictField s U y z = _ at he'
  rw [hz,he',ite_eq_left hu',hz' hu']

#print axioms exact_observations

end NonLocalLib.Application.I3.Exterior
