module

public import NonLocalLib.Application.B2GeometricProblems
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# B2 · A boundary-degenerate example on the unit interval

The horizon is the distance to the boundary. It has no positive uniform
lower bound. Couple each half to the adjacent sixth of the central third.
The longer bond from the central point supplies the lower bound on the
symmetrized density. No spectral estimate is assumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B2.UnitInterval
open MeasureTheory Set Metric
open NonLocalLib.Core
open scoped ENNReal NNReal

def domain := Ioo (0:ℝ) 1
def horizon (x : ℝ) := min x (1-x)
def row (x s : ℝ) := if s < horizon x then 3/(2*(horizon x)^3) else 0

theorem radius {x : ℝ} (hx : x ∈ domain) :
    0 < horizon x ∧ horizon x ≤ 1/2 ∧ horizon x ≤ infDist x domainᶜ := by
  obtain ⟨h₁,h₂⟩ := hx
  have ha := min_le_left x (1-x)
  have hb := min_le_right x (1-x)
  refine ⟨lt_min h₁ (by linarith),by unfold horizon; linarith,?_⟩
  rw [le_infDist (show (domainᶜ).Nonempty from ⟨0,by simp [domain]⟩)]
  intro y hy
  simp only [domain,mem_compl_iff,mem_Ioo,not_and] at hy
  rw [horizon,Real.dist_eq]
  rcases le_or_gt y 0 with h|h
  · exact ha.trans (by linarith [le_abs_self (x-y)])
  exact hb.trans (by linarith [neg_le_abs (x-y),not_lt.mp (hy h)])

theorem row_profile {x : ℝ} (hx : x ∈ domain) : Isotropic.Profile ℝ (row x) := by
  obtain ⟨hp,hu,_⟩ := radius hx
  let f := fun y : ℝ => 3/(2*(horizon x)^3) * y^2
  have he : (fun y : ℝ => row x ‖y‖ * ‖y‖^2) = (Ioo (-horizon x) (horizon x)).indicator f := by
    funext y
    simp [row,Real.norm_eq_abs,indicator,abs_lt,f,ite_mul]
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
  · intro s _
    unfold row; split <;> positivity
  · intro s h
    exact ite_eq_right (by linarith : ¬ s < horizon x)
  · rw [he,integrable_indicator_iff measurableSet_Ioo]
    exact (show Continuous f by unfold f; fun_prop).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  rw [he,integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -horizon x ≤ horizon x)]
  unfold f
  rw [intervalIntegral.integral_const_mul,integral_pow,Module.finrank_self]
  norm_num
  field_simp
  ring

theorem assumptions : Rows domain horizon row 1 := by
  refine ⟨isOpen_Ioo,isBounded_Ioo _ _,le_rfl,?_,?_,fun _ hx => row_profile hx,?_⟩
  · have h : Measurable horizon := by unfold horizon; fun_prop
    exact Measurable.ite (measurableSet_lt measurable_snd (h.comp measurable_fst))
      (by fun_prop) measurable_const
  · intro x hx
    obtain ⟨hp,hu,hd⟩ := radius hx
    exact ⟨hp,by linarith,hd⟩
  intro x hx s hs
  exact ite_eq_right (not_lt.mpr hs)

def leftCell := Ioo (0:ℝ) (1/2)
def rightCell := Ico (1/2:ℝ) 1
def innerLeft := Ioo (1/3:ℝ) (1/2)
def innerRight := Ico (1/2:ℝ) (2/3)
def middle := Ioo (1/3:ℝ) (2/3)

def anchor := ENNReal.ofReal 3 • reg middle

def plan := ENNReal.ofReal 6 • ((reg leftCell).prod (reg innerLeft) +
  (reg rightCell).prod (reg innerRight))

theorem split_mass {a b : ℝ} (hl : a < 1/2) (hr : 1/2 < b) :
    reg (Ioo a (1/2)) + reg (Ico (1/2) b) = reg (Ioo a b) := by
  have h : Disjoint (Ioo a (1/2)) (Ico (1/2) b) :=
    disjoint_left.mpr fun _ hx hy => (not_le.mpr hx.2) hy.1
  rw [reg,reg,reg,← Measure.restrict_union h measurableSet_Ico]
  congr 1
  ext x
  simp only [mem_union,mem_Ioo,mem_Ico]
  grind

theorem anchor_total : IsProbabilityMeasure anchor := by
  constructor
  rw [anchor,smul_apply,smul_eq_mul,reg,Measure.restrict_apply_univ,
    middle,Real.volume_Ioo,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem first : plan.fst = reg domain := by
  unfold plan Measure.fst
  rw [Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_add _ _ measurable_fst,
    Measure.map_fst_prod,Measure.map_fst_prod,smul_add,smul_smul,smul_smul]
  simp only [reg,Measure.restrict_apply_univ,innerLeft,innerRight,Real.volume_Ioo,Real.volume_Ico,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6)]
  norm_num
  exact split_mass (by norm_num) (by norm_num)

theorem second : plan.snd = anchor := by
  unfold plan Measure.snd
  rw [Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_add _ _ measurable_snd,
    Measure.map_snd_prod,Measure.map_snd_prod,smul_add,smul_smul,smul_smul]
  unfold leftCell rightCell
  have h₁ : reg (Ioo (0:ℝ) (1/2)) univ = ENNReal.ofReal (1/2) := by
    rw [reg,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero]
  have h₂ : reg (Ico (1/2:ℝ) 1) univ = ENNReal.ofReal (1/2) := by
    rw [reg,Measure.restrict_apply_univ,Real.volume_Ico]; norm_num
  rw [h₁,h₂,← ENNReal.ofReal_mul (by norm_num),← smul_add,innerLeft,innerRight,
    split_mass (by norm_num) (by norm_num),show (6:ℝ)*(1/2)=3 by norm_num]
  rfl

theorem row_bound {x y : ℝ} (hy : y ∈ domain) (h : |x-y| < horizon y) :
    12 ≤ row y ‖y-x‖ := by
  obtain ⟨hp,hu,_⟩ := radius hy
  rw [norm_sub_rev,Real.norm_eq_abs,row,ite_eq_left h,le_div_iff₀ (by positivity)]
  nlinarith [pow_le_pow_left₀ hp.le hu 3]

theorem local_weight {x y : ℝ} (hx : x ∈ domain) (hy : y ∈ domain)
    (h : |x-y| < horizon y) : ENNReal.ofReal 6 ≤ (weight row (x,y) : ℝ≥0∞) := by
  have hq := (row_profile hx).nonneg ‖y-x‖ (norm_nonneg _)
  change ENNReal.ofReal 6 ≤ ENNReal.ofReal (kernel row x y)
  apply ENNReal.ofReal_le_ofReal
  rw [kernel]
  linarith [row_bound hy h]

theorem reg_prod {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h₁ : s ⊆ domain) (h₂ : t ⊆ domain) :
    (reg s).prod (reg t) = ((reg domain).prod (reg domain)).restrict (s ×ˢ t) := by
  have he {u : Set ℝ} (hu : MeasurableSet u) (hi : u ⊆ domain) :
      reg u = (reg domain).restrict u := by
    rw [reg,reg,Measure.restrict_restrict hu,inter_eq_left.mpr hi]
  rw [he hs h₁,he ht h₂,Measure.prod_restrict]

theorem block_cost {s : Set (ℝ × ℝ)} {c : ℝ≥0∞} (hs : MeasurableSet s)
    (hc : ∀ z ∈ s, c ≤ (weight row z : ℝ≥0∞)) :
    c • ((reg domain).prod (reg domain)).restrict s ≤ bonds domain row := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply hA,bonds,withDensity_apply _ hA]
  let μ := (reg domain).prod (reg domain)
  calc
    c * μ (A ∩ s) = ∫⁻ _ in A ∩ s, c ∂μ := by simp
    _ ≤ ∫⁻ z in A ∩ s, (weight row z : ℝ≥0∞) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hA.inter hs)] with z hz
      exact hc z hz.2
    _ ≤ _ := lintegral_mono_set inter_subset_left

/-- The two transport blocks are disjoint, so the density is six on
their union. Bounding the two blocks separately would double the cost. -/
theorem transport : plan ≤ bonds domain row := by
  have hl : leftCell ⊆ domain := fun _ h => ⟨h.1,by linarith [h.2]⟩
  have hr : rightCell ⊆ domain := fun _ h => ⟨by linarith [h.1],h.2⟩
  have hi : innerLeft ⊆ domain := fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
  have hj : innerRight ⊆ domain := fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
  have hd : Disjoint (leftCell ×ˢ innerLeft) (rightCell ×ˢ innerRight) :=
    disjoint_left.mpr fun _ hx hy => (not_le.mpr hx.1.2) hy.1.1
  have hm : MeasurableSet (rightCell ×ˢ innerRight) := measurableSet_Ico.prod measurableSet_Ico
  rw [plan,reg_prod (s:=leftCell) (t:=innerLeft) measurableSet_Ioo measurableSet_Ioo hl hi,
    reg_prod (s:=rightCell) (t:=innerRight) measurableSet_Ico measurableSet_Ico hr hj,← Measure.restrict_union hd hm]
  apply block_cost ((measurableSet_Ioo.prod measurableSet_Ioo).union hm)
  rintro ⟨x,y⟩ (⟨hx,hy⟩ | ⟨hx,hy⟩)
  · apply local_weight (hl hx) (hi hy)
    exact abs_lt.mpr (by unfold horizon; rw [min_eq_left (by linarith [hy.2])]; constructor <;>
      linarith [hx.1,hx.2,hy.1])
  · apply local_weight (hr hx) (hj hy)
    exact abs_lt.mpr (by unfold horizon; rw [min_eq_right (by linarith [hy.1])]; constructor <;>
      linarith [hx.1,hx.2,hy.2])

/-- Both directions contribute on the central third. -/
theorem mixing : ENNReal.ofReal 12 • (reg middle).prod (reg middle) ≤ bonds domain row := by
  have hi : middle ⊆ domain := fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
  have h {x y : ℝ} (hx : x ∈ middle) (hy : y ∈ middle) : |x-y| < horizon y := by
    rw [horizon,lt_min_iff,abs_lt,abs_lt]
    constructor <;> constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  rw [reg_prod (s:=middle) (t:=middle) measurableSet_Ioo measurableSet_Ioo hi hi]
  apply block_cost (measurableSet_Ioo.prod measurableSet_Ioo)
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change ENNReal.ofReal 12 ≤ ENNReal.ofReal (kernel row x y)
  apply ENNReal.ofReal_le_ofReal
  have hr := row_bound (hi hx) (h hy hx)
  rw [norm_sub_rev] at hr
  rw [kernel]
  linarith [row_bound (hi hy) (h hx hy)]

theorem scale_measure {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    (h : μ ≤ ν) (c : ℝ≥0∞) : c • μ ≤ c • ν := by
  apply Measure.le_iff.mpr
  intro s _
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right (h s) _

theorem interval_drift :
    ∃ d : Coupling.Drift (reg domain) anchor plan (bonds domain row), d.constant = 19/4 := by
  have hi : middle ⊆ domain := fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
  refine ⟨⟨0,1,1,3/4,3,le_rfl,zero_lt_one,zero_le_one,by norm_num,by norm_num,
    first,?_,?_,?_,?_⟩,by norm_num [Coupling.Drift.constant]⟩
  · simp [second]
  · exact scale_measure (Measure.restrict_mono hi le_rfl) _
  · simpa using transport
  unfold anchor
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    ← ENNReal.ofReal_mul (by norm_num),show (3:ℝ)*3=9 by norm_num]
  have h := scale_measure mixing (ENNReal.ofReal (3/4))
  rwa [smul_smul,← ENNReal.ofReal_mul (by norm_num),show (3:ℝ)/4*12=9 by norm_num] at h

scoped instance finite_reg : IsFiniteMeasure (reg domain) :=
  ⟨by simp [reg, domain, Real.volume_Ioo]⟩

theorem mean_zero : Gap (mass domain row).ker := by
  let _ : IsProbabilityMeasure anchor := anchor_total
  obtain ⟨d,_⟩ := interval_drift
  have hp : 0 < volume.real domain := by simp [domain, Measure.real, Real.volume_Ioo]
  exact (four_problems assumptions hp d).1

/-- A concrete squared-norm bound for this row, without a uniform horizon. -/
theorem quantitative (u : State domain row) (hu : u ∈ (mass domain row).ker) :
    ‖J domain row u‖ ^ 2 ≤ 19/4 * ‖G domain row u‖ ^ 2 := by
  let _ : IsProbabilityMeasure anchor := anchor_total
  obtain ⟨d,hd⟩ := interval_drift
  rw [← hd]
  exact mean_poincare assumptions d u hu

#print axioms quantitative
#print axioms mean_zero
#print axioms assumptions
#print axioms interval_drift
#print axioms first
#print axioms second

open Coupling
open scoped RealInnerProductSpace

/-!
## Dirichlet data

On the strip (0,t), take a second point in (0,t/4). The larger of the
two coordinates sees the other, so the bond density is at least 1/(2 t³).
The squared mass on (0,t) is bounded by eight times the squared mass on
(0,t/4) plus 16 t² times the energy. Since 8/4² < 1, iteration works down
to the scale where a compactly supported test vanishes. We pass a closed
inequality to the graph closure, without assuming that a general element
of the closure vanishes on a neighborhood.
-/

/-- Restriction to a left-hand interval. -/
def strip (t : ℝ) := Ioo (0:ℝ) t

theorem sub_domain {t : ℝ} (ht : t ≤ 1/2) : strip t ⊆ domain :=
  fun _ h => ⟨h.1,by linarith [h.2]⟩

theorem strip_weight {t x y : ℝ} (ht : t ≤ 1/2)
    (hx : x ∈ strip t) (hy : y ∈ strip t) :
    1/(2*t^3) ≤ kernel row x y := by
  have hp := hx.1.trans hx.2
  have hh {a b : ℝ} (ha : a ∈ strip t) (hb : b ∈ strip t) (h : a ≤ b) :
      1/t^3 ≤ row b ‖a-b‖ := by
    have h₁ := hb.1
    have h₂ : horizon b = b := min_eq_left (by linarith [hb.2])
    have h₃ : |a-b| < b := abs_lt.mpr ⟨by linarith [ha.1],by linarith⟩
    rw [row,h₂,Real.norm_eq_abs,ite_eq_left h₃]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_le_pow_left₀ h₁.le hb.2.le 3,pow_pos hp 3]
  unfold kernel
  rcases le_total y x with h|h
  · have h₁ := (row_profile (sub_domain ht hy)).nonneg ‖y-x‖ (norm_nonneg _)
    have h₂ := hh hy hx h
    rw [show 1/(2*t^3) = (1/t^3)/2 by ring]
    linarith
  have h₁ := (row_profile (sub_domain ht hx)).nonneg ‖y-x‖ (norm_nonneg _)
  have h₂ := hh hx hy h
  rw [norm_sub_rev] at h₂
  rw [show 1/(2*t^3) = (1/t^3)/2 by ring]
  linarith

theorem strip_cost {t : ℝ} (hp : 0 < t) (ht : t ≤ 1/2) :
    (reg (strip t)).prod (reg (strip (t/4))) ≤
      ENNReal.ofReal (2*t^3) • bonds domain row := by
  have hr : t/4 ≤ 1/2 := by linarith
  rw [reg_prod (s:=strip t) (t:=strip (t/4)) measurableSet_Ioo measurableSet_Ioo
      (sub_domain ht) (sub_domain hr)]
  have hw : ∀ z ∈ strip t ×ˢ strip (t/4), ENNReal.ofReal (1/(2*t^3)) ≤
      (weight row z : ℝ≥0∞) := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact ENNReal.ofReal_le_ofReal (strip_weight ht hx ⟨hy.1,by linarith [hy.2]⟩)
  have H := scale_measure (block_cost (s:=strip t ×ˢ strip (t/4))
    (measurableSet_Ioo.prod measurableSet_Ioo) hw) (ENNReal.ofReal (2*t^3))
  rwa [smul_smul,← ENNReal.ofReal_mul (by positivity),
    show 2*t^3 * (1/(2*t^3)) = 1 by field_simp,ENNReal.ofReal_one,one_smul] at H

scoped instance finite_strip (t : ℝ) : IsFiniteMeasure (reg (strip t)) :=
  ⟨by simp [reg, strip, Real.volume_Ioo]⟩

theorem strip_length {t : ℝ} (ht : 0 < t) :
    (reg (strip t)).real univ = t := by
  simp [reg,strip,Measure.real,Real.volume_Ioo,ht.le]

theorem strip_le {t : ℝ} (ht : t ≤ 1/2) : reg (strip t) ≤ reg domain :=
  Measure.restrict_mono (sub_domain ht) le_rfl

def piece (u : State domain row) (t : ℝ) := ∫ x, (J domain row u x)^2 ∂reg (strip t)

/-- Estimate at one scale from the next smaller interval. -/
theorem one_scale (u : State domain row) {t : ℝ} (hp : 0 < t) (ht : t ≤ 1/2) :
    piece u t ≤ 16*t^2*‖G domain row u‖^2 + 8*piece u (t/4) := by
  let f := J domain row u
  let μ := reg (strip t)
  let ν := reg (strip (t/4))
  have hs : Integrable (fun x => f x ^ 2) (reg domain) := (Lp.memLp f).integrable_sq
  have hm : Integrable (fun x => f x ^ 2) μ := hs.mono_measure (strip_le ht)
  have hn : Integrable (fun x => f x ^ 2) ν := hs.mono_measure (strip_le (by linarith))
  obtain ⟨hi,he⟩ := assumptions.weighted u
  obtain ⟨hj,hb⟩ := sq_cost_control (strip_cost hp ht) (by positivity) hi
  rw [he] at hb
  have hz : (∫ z, f z.1 ^ 2 ∂μ.prod ν) ≤
      ∫ z, 2 * jumpSq f z + 2 * f z.2 ^ 2 ∂μ.prod ν := by
    apply integral_mono (hm.comp_fst ν) ((hj.const_mul _).add ((hn.comp_snd μ).const_mul _))
    intro z
    change f z.1 ^ 2 ≤ 2 * (f z.2 - f z.1)^2 + 2 * f z.2 ^ 2
    nlinarith [sq_nonneg (2*f z.2 - f z.1)]
  rw [integral_add (hj.const_mul _) ((hn.comp_snd μ).const_mul _),
    integral_const_mul,integral_const_mul,integral_fun_fst (fun x => f x ^ 2),
    integral_fun_snd (fun x => f x ^ 2),smul_eq_mul,smul_eq_mul,
    strip_length (show 0 < t/4 by positivity),strip_length hp] at hz
  apply le_of_mul_le_mul_left _ (show 0 < t/4 by positivity)
  unfold piece
  dsimp only [f,μ,ν] at hz
  linarith only [hz,hb]

def Vacant (u : State domain row) :=
  ∃ r : ℝ, 0 < r ∧ ∀ᵐ x ∂reg domain, x ∈ strip r → J domain row u x = 0

theorem compact_vacant {u : State domain row} (hu : u ∈ compactStates domain row) :
    Vacant u := by
  obtain ⟨f,_,_,hs,he⟩ := hu
  have hz : (0:ℝ) ∉ tsupport f := fun h => (lt_irrefl (0:ℝ)) (hs h).1
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ((isClosed_tsupport f).isOpen_compl.mem_nhds hz)
  refine ⟨r,hr,?_⟩
  filter_upwards [he] with x hx
  intro h
  rw [hx]
  apply image_eq_zero_of_notMem_tsupport
  apply hb
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos h.1]
  exact h.2

theorem span_vacant {u : State domain row}
    (hu : u ∈ Submodule.span ℝ (compactStates domain row)) : Vacant u := by
  induction hu using Submodule.span_induction with
  | mem _ h => exact compact_vacant h
  | zero =>
    refine ⟨1,one_pos,?_⟩
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (reg domain)] with x hx
    exact fun _ => hx
  | add u v _ _ hu hv =>
    obtain ⟨a,ha,hf⟩ := hu
    obtain ⟨b,hb,hg⟩ := hv
    refine ⟨min a b,lt_min ha hb,?_⟩
    rw [map_add]
    filter_upwards [hf,hg,Lp.coeFn_add (J domain row u) (J domain row v)] with x hx hy hz
    intro h
    rw [hz,Pi.add_apply,hx ⟨h.1,lt_of_lt_of_le h.2 (min_le_left _ _)⟩,
      hy ⟨h.1,lt_of_lt_of_le h.2 (min_le_right _ _)⟩,add_zero]
  | smul c u _ hu =>
    obtain ⟨a,ha,hf⟩ := hu
    refine ⟨a,ha,?_⟩
    rw [map_smul]
    filter_upwards [hf,Lp.coeFn_smul c (J domain row u)] with x hx hz
    intro h
    rw [hz,Pi.smul_apply,hx h,smul_zero]

theorem strip_bound {u : State domain row} (hv : Vacant u)
    {t : ℝ} (hp : 0 < t) (ht : t ≤ 1/2) :
    piece u t ≤ 32*t^2*‖G domain row u‖^2 := by
  obtain ⟨r,hr,hz⟩ := hv
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < r/t by positivity)
    (show (1:ℝ)/4 < 1 by norm_num)
  rw [lt_div_iff₀ hp] at hn
  induction n generalizing t with
  | zero =>
    rw [pow_zero,one_mul] at hn
    have he : piece u t = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Filter.Eventually.filter_mono (ae_mono (strip_le ht)) hz,
        ae_restrict_mem (show MeasurableSet (strip t) from measurableSet_Ioo)] with x hx hx'
      simp [hx ⟨hx'.1,lt_trans hx'.2 hn⟩]
    rw [he]
    positivity
  | succ n ih =>
    have ha := ih (t:=t/4) (by positivity) (by linarith) (by
      rw [pow_succ] at hn
      linarith)
    linarith only [one_scale u hp ht,ha]

theorem separation {u : State domain row} (hv : Vacant u) :
    (1:ℝ)/2 ≤ 2 * ‖J domain row u - J domain row (unitState domain row)‖^2 +
      16 * ‖G domain row u‖^2 := by
  let μ := reg (strip (1/2))
  let f := J domain row u
  let v := J domain row (unitState domain row)
  have ht : μ ≤ reg domain := strip_le le_rfl
  have hn : Integrable (fun x => ((f-v) x)^2) (reg domain) := (Lp.memLp (f-v)).integrable_sq
  have hs : Integrable (fun x => (f x)^2) μ := (Lp.memLp f).integrable_sq.mono_measure ht
  have he : ⇑v =ᵐ[reg domain] (fun _ => (1:ℝ)) := Lp.coeFn_const 2 (reg domain) _
  have h₁ : (∫ _ : ℝ, (1:ℝ) ∂μ) ≤ ∫ x, 2*((f-v) x)^2 + 2*(f x)^2 ∂μ := by
    apply integral_mono_ae (integrable_const _) (((hn.mono_measure ht).const_mul _).add (hs.const_mul _))
    filter_upwards [Filter.Eventually.filter_mono (ae_mono ht) he,
      Filter.Eventually.filter_mono (ae_mono ht) (Lp.coeFn_sub f v)] with x hx hs'
    change 1 ≤ 2*((f-v) x)^2 + 2*(f x)^2
    rw [hs',Pi.sub_apply,hx]
    nlinarith [sq_nonneg (2*f x-1)]
  rw [integral_const,strip_length (by norm_num : (0:ℝ)<1/2),smul_eq_mul,mul_one,
    integral_add ((hn.mono_measure ht).const_mul _) (hs.const_mul _),
    integral_const_mul,integral_const_mul] at h₁
  have h₂ := integral_mono_measure ht (ae_of_all _ fun x =>
    show 0 ≤ ((f-v) x)^2 from sq_nonneg _) hn
  have h₃ := strip_bound hv (by norm_num : (0:ℝ)<1/2) le_rfl
  have h₄ : ‖f-v‖^2 = ∫ x, ((f-v) x)^2 ∂reg domain := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Real.inner_apply,sq]
  change _ ≤ 2 * ‖f-v‖^2 + _
  change (∫ x, (f x)^2 ∂μ) ≤ _ at h₃
  linarith only [h₁,h₂,h₃,h₄]

/-- Compactly supported tests stay a positive graph distance from one.
The assertion holds in the graph closure, where tests need not vanish
on any interval. -/
theorem excludes_unit : unitState domain row ∉ variationD domain row := by
  let S := {u : State domain row | (1:ℝ)/2 ≤
    2 * ‖J domain row u - J domain row (unitState domain row)‖^2 +
      16 * ‖G domain row u‖^2}
  have hS : IsClosed S := isClosed_le continuous_const (by fun_prop)
  have hs : (↑(Submodule.span ℝ (compactStates domain row)) : Set (State domain row)) ⊆ S :=
    fun _ h => separation (span_vacant h)
  intro h
  have hn := closure_minimal hs hS h
  have hg : G domain row (unitState domain row) = 0 := rfl
  change (1:ℝ)/2 ≤ 2 * ‖J domain row (unitState domain row) -
    J domain row (unitState domain row)‖^2 + 16 * ‖G domain row (unitState domain row)‖^2 at hn
  norm_num [hg] at hn

theorem dirichlet_gap : Gap (variationD domain row) := by
  have hp : 0 < volume.real domain := by simp [domain, Measure.real, Real.volume_Ioo]
  exact (gap_transfer hp mean_zero _ (Submodule.isClosed_topologicalClosure _)).mpr excludes_unit

/-- The concrete kernel gives lifted Dirichlet and shifted Neumann
solvability, including both zero lifts, and the exact compatibility condition
for the pure Neumann problem on all tests. -/
theorem solved :
    (∀ (g : State domain row) (F : StrongDual ℝ (State domain row)), ∃! u,
      u - g ∈ variationD domain row ∧ ∀ v ∈ variationD domain row,
        form domain row (J domain row u) (J domain row v) = F v) ∧
    (∀ (a : State domain row) (F : StrongDual ℝ (State domain row)), ∃! u,
      (∫ x in domain, J domain row (u-a) x) = 0 ∧
        ∀ v, (∫ x in domain, J domain row v x) = 0 →
        form domain row (J domain row u) (J domain row v) =
          F v + form domain row (J domain row a) (J domain row v)) ∧
    ∀ F : StrongDual ℝ (State domain row),
      (∃! u, (∫ x in domain, J domain row u x) = 0 ∧
        (∀ v, form domain row (J domain row u) (J domain row v) = F v) ∧
        ∀ w, (∀ v, form domain row (J domain row w) (J domain row v) = F v) ↔
          ∃ t : ℝ, w = u + t • unitState domain row) ↔ F (unitState domain row) = 0 := by
  let _ : IsProbabilityMeasure anchor := anchor_total
  obtain ⟨d,_⟩ := interval_drift
  have hp : 0 < volume.real domain := by simp [domain, Measure.real, Real.volume_Ioo]
  obtain ⟨_,_,hd,hn⟩ := four_problems assumptions hp d
  exact ⟨hd.mp excludes_unit,hn⟩

#print axioms solved
#print axioms one_scale
#print axioms strip_bound
#print axioms excludes_unit
#print axioms dirichlet_gap

end NonLocalLib.Application.B2.UnitInterval
