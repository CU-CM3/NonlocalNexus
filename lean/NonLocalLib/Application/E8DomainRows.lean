module

public import NonLocalLib.Application.E8FifthKernelRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer of Euclidean Green bounds to the domain measure, with no exterior rows. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : X → X → ℝ}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
    {e : X → Y} {J : Y → ℝ} {F : X → ℝ} {s γ a b C m K : ℝ}
    {Φ S : X → ℝ}

/-- Pull a translation majorant back along domain coordinates. -/
theorem row_on_domain (he : Measurable e) (hμ : μ.map e ≤ volume)
    (hm : Measurable J) (hj : Integrable J) (hn : ∀ z, 0 ≤ J z)
    (hf : Measurable F) (hp : ∀ y, 0 ≤ F y) (x : Y)
    (hb : ∀ᵐ y ∂μ, F y ≤ J (x-e y)) :
    Integrable F μ ∧ (∫ y, F y ∂μ) ≤ ∫ z, J z := by
  have hM : Measurable (fun z => J (x-z)) := hm.comp (measurable_const.sub measurable_id)
  obtain ⟨hi,hv⟩ := translate hμ hj hn hM (fun _ => hn _) x (Eventually.of_forall fun _ => le_rfl)
  have hi' := hi.comp_measurable he
  have hw := hi'.mono_nonneg hf.aestronglyMeasurable (Eventually.of_forall hp) hb
  rw [integral_map he.aemeasurable hM.aestronglyMeasurable] at hv
  exact ⟨hw,(integral_mono_ae hw hi' hb).trans hv⟩

/-- The two boundary factors from (29). -/
def edgeFactor (φ d γ : ℝ) := min (φ/d^γ) 1

/-- The lower and upper estimates use the ground state. The coordinates
may be the subtype inclusion, so exterior Green values are not needed. -/
structure KernelBounds (μ : Measure X) (G : X → X → ℝ) (e : X → Y) (Φ : X → ℝ)
    (s γ a b C : ℝ) : Prop where
  coordinates : Measurable e
  measure : μ.map e ≤ volume
  order : 0 < s
  lower : 0 < a
  upper : 0 ≤ C
  weight : Measurable Φ
  positive : ∀ x, 0 < Φ x
  bounded : ∃ A, ∀ x, Φ x ≤ A
  measurable : Measurable (Function.uncurry G)
  nonneg : ∀ x y, 0 ≤ G x y
  symmetric : ∀ x y, G x y = G y x
  estimates : ∀ x, ∀ᵐ y ∂μ, ‖e x-e y‖ < b ∧
    a*Φ x*Φ y ≤ G x y ∧
    G x y ≤ C*‖e x-e y‖^(-((finrank ℝ Y:ℝ)-2*s)) *
      edgeFactor (Φ x) ‖e x-e y‖ γ * edgeFactor (Φ y) ‖e x-e y‖ γ

variable [Nontrivial Y]

-- claim: E8-t2-3@2
/-- Either boundary exponent gives one common row bound and uniform
tail integrability. These are consequences of (29). -/
theorem KernelBounds.green (k : KernelBounds μ G e Φ s γ a b C) :
    ∃ K, Green μ G K := by
  let J := (ball (0:Y) b).indicator (fun z => C*‖z‖^(-((finrank ℝ Y:ℝ)-2*s)))
  have hm : Measurable J := (measurable_const.mul
    (measurable_id.norm.pow_const _)).indicator measurableSet_ball
  have hi : Integrable J := power_majorant k.order k.upper b
  have hn (z : Y) : 0 ≤ J z := Set.indicator_nonneg
    (fun _ _ => mul_nonneg k.upper (Real.rpow_nonneg (norm_nonneg _) _)) _
  have hrow (x : X) : Measurable (G x) := k.measurable.comp (measurable_const.prodMk measurable_id)
  have hG (x : X) : ∀ᵐ y ∂μ, G x y ≤ J (e x-e y) := by
    filter_upwards [k.estimates x] with y hy
    have hb : e x-e y ∈ ball (0:Y) b := by simpa only [mem_ball,dist_zero_right] using hy.1
    rw [show J (e x-e y) = _ from indicator_of_mem hb _]
    have h₀ := mul_nonneg k.upper
      (Real.rpow_nonneg (norm_nonneg (e x-e y)) (-((finrank ℝ Y:ℝ)-2*s)))
    have hx : 0 ≤ edgeFactor (Φ x) ‖e x-e y‖ γ :=
      le_min (div_nonneg (k.positive x).le (Real.rpow_nonneg (norm_nonneg _) _)) zero_le_one
    exact hy.2.2.trans ((mul_le_of_le_one_right (mul_nonneg h₀ hx) (min_le_right _ _)).trans
      (mul_le_of_le_one_right h₀ (min_le_right _ _)))
  have h x := row_on_domain k.coordinates k.measure hm hi hn (hrow x) (k.nonneg x) (e x) (hG x)
  refine ⟨1+(∫ z, J z),add_pos_of_pos_of_nonneg one_pos (integral_nonneg hn),
    k.measurable,k.nonneg,?_,k.symmetric,fun x => (h x).1,fun x => (h x).2.trans
      (le_add_of_nonneg_left zero_le_one),?_⟩
  · intro x
    filter_upwards [k.estimates x] with y hy
    exact (mul_pos (mul_pos k.lower (k.positive x)) (k.positive y)).trans_le hy.2.1
  intro ε hε
  obtain ⟨B,hB,hj⟩ := row_tail hm hi hn hε
  have hT : Measurable (fun z => max (J z-B) 0) := (hm.sub measurable_const).max measurable_const
  have hN (z : Y) : 0 ≤ max (J z-B) 0 := le_max_right _ _
  have hI : Integrable (fun z => max (J z-B) 0) := hi.mono_nonneg
    hT.aestronglyMeasurable (Eventually.of_forall hN)
    (Eventually.of_forall fun z => max_le (sub_le_self _ hB.le) (hn _))
  refine ⟨B,hB,?_⟩
  intro x
  exact (row_on_domain k.coordinates k.measure hT hI hN
    (((hrow x).sub measurable_const).max measurable_const) (fun _ => le_max_right _ _) (e x)
    ((hG x).mono fun _ hw => max_le_max (sub_le_sub hw le_rfl) le_rfl)).2.trans hj

#print axioms row_on_domain
namespace KernelBounds
#print axioms green
end KernelBounds

end NonLocalLib.Application.E8Fifth
