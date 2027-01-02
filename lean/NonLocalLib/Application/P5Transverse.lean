module

public import NonLocalLib.Application.P5RayAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · From a projected integral to a scalar bond energy

Use the ball average with q = R e. The factor R² from this choice
accounts for the difference between a unit reading and a reading
along a full chord vector.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5.Directional

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open JumpSpace Probe BondHistory RadialMoment BoundedAverage
variable {d : ℕ} {Ω U : Set (V d)} {ρ g : ℝ → ℝ} {δ D R a c : ℝ}
    {f : V d → V d} {w : V d → ℝ}

def component (f : V d → V d) (e : V d) (x : V d) := ⟪f x,e⟫

theorem component_sq (hf : MemLp f 2 volume) (hm : Measurable f) (e : V d) :
    BondScale.Square (component f e) :=
  ⟨hm.inner measurable_const,(hf.inner_const e).integrable_sq⟩

theorem component_jump (f : V d → V d) (e z : V d) (R : ℝ) :
    jump f z (R • e) = R^2 * BondScale.shift univ (component f e) z := by
  simp only [jump,inc,BondScale.shift,BondScale.increment,component,
    mem_univ,and_self,↓reduceIte,real_inner_smul_right,inner_sub_left,← mul_sub,mul_pow,integral_const_mul]

def indicatorProfile (r : ℝ) := if r < 1 then (1:ℝ) else 0

theorem indicator_core : BondScale.Core indicatorProfile (1/2) 1 := by
  refine ⟨by norm_num,by norm_num,one_pos,fun r _ => ?_,fun r hr => ?_⟩
  · unfold indicatorProfile
    split <;> norm_num
  rw [indicatorProfile,ite_eq_left (show r < 1 from hr.2.trans_lt (by norm_num))]

theorem scalar_energy (hf : MemLp f 2 volume) (hm : Measurable f)
    (hR : 0 < R) (hi : Integrable (budgetRay f R))
    {e : V d} (he : ‖e‖ ≤ 1) {L : ℝ} (hl : (∫ z, budgetRay f R z) ≤ L * R^(d+4)) :
    BondScale.FiniteEnergy univ (component f e) indicatorProfile R ∧
    BondScale.energy univ (component f e) indicatorProfile R ≤ 48*L := by
  let s := BondScale.shift univ (component f e)
  let J := ∫ z, budgetRay f R z
  let b := 32*J / ballMass d R
  have hb := ballMass_pos d hR
  have hi' : Integrable (fun z => 16*budgetRay f R z + (ball (0:V d) R).indicator
      (fun _ => b) z) := (hi.const_mul 16).add
        ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball)
  have hme : Measurable s := (component_sq hf hm e).meas_shift MeasurableSet.univ
  let T := fun z : V d => BondScale.scaled d indicatorProfile R ‖z‖ * s z
  have ht : Measurable T := by
    have h : Measurable indicatorProfile := Measurable.ite
      (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
    exact ((h.comp (measurable_norm.div_const R)).div_const _).mul hme
  have hn (z : V d) : 0 ≤ T z :=
    mul_nonneg (indicator_core.scaled_nonneg hR _ (norm_nonneg z))
      (BondScale.shift_nonneg _ _ _)
  have hp (z : V d) : T z ≤ (16*budgetRay f R z + (ball (0:V d) R).indicator
      (fun _ => b) z) / R^(d+4) := by
    have hnn : 0 ≤ budgetRay f R z := indicator_nonneg (fun _ _ => jump_nn _ _ _) _
    unfold T BondScale.scaled indicatorProfile
    by_cases hz : ‖z‖ < R
    · rw [ite_eq_left ((div_lt_one hR).mpr hz),indicator_of_mem (mem_ball_zero_iff.mpr hz),
        budgetRay,indicator_of_mem (mem_ball_zero_iff.mpr (by linarith : ‖z‖ < 3*R))]
      have hq : ‖R • e‖ ≤ R := by
        rw [norm_smul,Real.norm_of_nonneg hR.le]
        exact mul_le_of_le_one_right hR.le he
      have hh := transverse hf hR hi hz.le hq
      rw [component_jump] at hh
      rw [le_div_iff₀ (by positivity),show d+4 = (d+2)+2 by omega,pow_add R (d+2) 2]
      calc
        _ = R^2*s z := by field_simp
        _ ≤ _ := hh
    rw [ite_eq_right (mt (div_lt_one hR).mp hz),
      indicator_of_notMem (mt mem_ball_zero_iff.mp hz),zero_div,zero_mul,add_zero]
    positivity
  have hT : Integrable T := by
    apply (hi'.div_const (R^(d+4))).mono' ht.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (hn z)]
    exact hp z
  unfold BondScale.FiniteEnergy BondScale.energy
  rw [finrank_euclideanSpace_fin]
  refine ⟨hT,(integral_mono hT (hi'.div_const _) hp).trans ?_⟩
  have hc : IntegrableOn (fun _ : V d => b) (ball 0 R) := integrableOn_const measure_ball_lt_top.ne
  rw [integral_div,integral_add (hi.const_mul 16) (hc.integrable_indicator measurableSet_ball),
    integral_const_mul,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul]
  have he' : volume.real (ball (0:V d) R) * b = 32 * J := mul_div_cancel₀ _ hb.ne'
  rw [he',div_le_iff₀ (by positivity)]
  unfold J
  linarith only [hl]

#print axioms scalar_energy

end NonLocalLib.Application.P5.Directional
