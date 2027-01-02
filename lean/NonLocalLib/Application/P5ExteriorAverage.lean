module

public import NonLocalLib.Application.P5Dilation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · Full-space diagonal and interior cross term

The comparison radius need not fit the shrinking collar. Keep the
diagonal term on the entire space. The mixed term can still be
evaluated on the original bounded domain since both endpoints enter.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open JumpSpace Probe BondHistory RadialMoment BoundedAverage
variable {d : ℕ} {Ω U : Set (V d)} {ρ g : ℝ → ℝ} {δ D B : ℝ}
    {f : V d → V d} {w : V d → ℝ}

structure Extends (u : H Ω) (f : V d → V d) : Prop where
  eq : f =ᵐ[fieldMeasure Ω] u
  out : ∀ x ∉ Ω, f x = 0
  meas : Measurable f
  square : MemLp f 2 volume

variable {u v : H Ω} {k : V d → V d}

theorem Extends.difference (h : Extends u f) (h' : Extends v k) :
    Extends (u - v) (f - k) where
  eq := (h.eq.sub h'.eq).trans (Lp.coeFn_sub u v).symm
  out x hx := by simp [h.out x hx,h'.out x hx]
  meas := h.meas.sub h'.meas
  square := h.square.sub h'.square

theorem Extends.norm_eq (h : Extends u f) (hΩ : MeasurableSet Ω) :
    (∫ x, ‖f x‖ ^ 2) = ‖u‖ ^ 2 := by
  have he : (fun x => ‖f x‖ ^ 2) = Ω.indicator (fun x => ‖f x‖ ^ 2) := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [hx,h.out]
  rw [he,integral_indicator hΩ,← integral_norm_sq]
  exact integral_congr_ae (h.eq.mono fun x hx => congrArg (fun v => ‖v‖ ^ 2) hx)

def crossing (w : V d → ℝ) (f : V d → V d) (p : V d × V d) :=
  ⟪f p.1,projector w p (f p.2)⟫

theorem Extends.mixed [IsFiniteMeasure (fieldMeasure Ω)] (h : Extends u f)
    (hΩ : MeasurableSet Ω) (hw : Minorant ρ D B w) :
    Integrable (crossing w f) (volume.prod volume) ∧
    (∫ p, crossing w f p ∂volume.prod volume) =
      ∫ p, BoundedAverage.mixed (projector w) u u p ∂both Ω := by
  have he : crossing w f = (Ω ×ˢ Ω).indicator (crossing w f) := by
    funext p
    by_cases hx : p.1 ∈ Ω
    · by_cases hy : p.2 ∈ Ω
      · exact (indicator_of_mem (show p ∈ Ω ×ˢ Ω from ⟨hx,hy⟩) _).symm
      simp [crossing,h.out _ hy,hy,projector]
    simp [crossing,h.out _ hx,hx]
  have hc : crossing w f =ᵐ[both Ω] BoundedAverage.mixed (projector w) u u := by
    filter_upwards [endpoints h.eq] with p hp
    rw [crossing,BoundedAverage.mixed,hp.1,hp.2]
  have hi := hw.rows.mixed_integrable u u
  unfold both fieldMeasure at hc
  unfold fieldMeasure at hi
  rw [Measure.prod_restrict] at hc hi
  unfold both fieldMeasure
  rw [he,integrable_indicator_iff (hΩ.prod hΩ),integral_indicator (hΩ.prod hΩ),
    Measure.prod_restrict]
  exact ⟨hi.congr hc.symm,integral_congr_ae hc⟩

theorem Minorant.shiftable (hw : Minorant ρ D B w)
    (hf : MemLp f 2 volume) (hm : Measurable f) :
    Integrable (shifted w f) (volume.prod volume) := by
  have hi := end_integrable hw.integrable hf
  have hj := (measurePreserving_prod_add_right (volume : Measure (V d)) volume).integrable_comp_of_integrable hi
  refine ((hi.add hj).const_mul 2).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    exact (hw.meas.comp measurable_fst).mul
      (((hm.comp (measurable_snd.add measurable_fst)).sub (hm.comp measurable_snd)).inner
        (axis_meas.comp measurable_fst) |>.pow_const 2)
  filter_upwards with p
  simp only [shifted,endpoint,Pi.add_apply,Function.comp_apply,inner_sub_left,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hw.nonneg _) (sq_nonneg _))]
  linarith only [mul_nonneg (hw.nonneg p.1)
    (sq_nonneg (⟪f (p.2+p.1),axis p.1⟫ + ⟪f p.2,axis p.1⟫))]

theorem Minorant.balance [IsFiniteMeasure (fieldMeasure Ω)]
    (hw : Minorant ρ D B w) (hΩ : MeasurableSet Ω) (h : Extends u f) :
    innerMoment d ρ D / 2 * ‖u‖ ^ 2 ≤ (d:ℝ) *
      ((∫ z, w z * chord f z) + 2 * ∫ p, mixed (projector w) u u p ∂both Ω) := by
  refine (mul_le_mul_of_nonneg_right hw.mass (sq_nonneg _)).trans ?_
  rw [← h.norm_eq hΩ,← end_mass (EuclideanSpace.basisFun (Fin d) ℝ)
    hw.radial hw.integrable hw.origin h.square]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  obtain ⟨hi,he⟩ := h.mixed hΩ hw
  have hm := measurePreserving_prod_add_swap (volume : Measure (V d)) volume
  have hif := hm.integrable_comp_of_integrable hi
  have ha : AEStronglyMeasurable (crossing w f)
      ((volume.prod volume).map (fun p => (p.2,p.2+p.1))) := by
    rw [hm.map_eq]
    exact hi.1
  have hs := hw.shiftable h.square h.meas
  have hsw := integral_prod _ hs
  simp_rw [integral_chord] at hsw
  have hh : (∫ p, (crossing w f ∘ (fun q => (q.2,q.2+q.1))) p ∂volume.prod volume) =
      ∫ p, crossing w f p ∂volume.prod volume := by
    simpa only [hm.map_eq,Function.comp_apply] using (integral_map hm.measurable.aemeasurable ha).symm
  rw [← he,← hh,← hsw,← integral_const_mul,← integral_add hs (hif.const_mul 2)]
  apply integral_mono (end_integrable hw.integrable h.square) (hs.add (hif.const_mul 2))
  intro p
  have hp : axis (-p.1) = -axis p.1 := by rw [axis,axis,norm_neg,smul_neg]
  simp only [endpoint,shifted,Pi.add_apply,Function.comp_apply,crossing,projector,projection,
    show p.2 - (p.2+p.1) = -p.1 by abel,hp,hw.radial (-p.1) p.1 (norm_neg _),
    real_inner_smul_right,inner_neg_right,inner_sub_left]
  linarith only [mul_nonneg (hw.nonneg p.1) (sq_nonneg ⟪f (p.2+p.1),axis p.1⟫)]

#print axioms Minorant.balance

end NonLocalLib.Application.P5
