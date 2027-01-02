module

public import NonLocalLib.Application.G1OracleBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Sharp leading constant for standardized Gaussian coordinate denoising. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1.Threshold
open ProbabilityTheory MeasureTheory Real Filter Topology Set
open scoped ENNReal NNReal Classical

variable {a u w x t m : ℝ} {D : ℝ → ℝ}

def universal (n : ℕ) : ℝ := √(2*Real.log (n:ℝ))

theorem universal_top : Tendsto universal atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact Real.tendsto_sqrt_atTop.comp
    ((Real.tendsto_log_atTop.comp hn).const_mul_atTop (by norm_num : (0:ℝ) < 2))

theorem universal_eq {n : ℕ} (hn : 0 < n) :
    universal n ^ 2 = 2*Real.log (n:ℝ) ∧ exp (universal n ^ 2/2) = (n:ℝ) := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he := Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.log_nonneg hp))
  refine ⟨he,?_⟩
  rw [universal,he,mul_div_cancel_left₀ _ (by norm_num),Real.exp_log (by positivity)]

/-- Both thresholding rules attain the leading constant in the minimax
oracle factor. The lower bound permits different measurable scalar rules
at all coordinates and assumes finite risk at every scalar signal. -/
theorem normalized_minimax :
    (∀ n : ℕ, 0 < n → ∀ soft : Bool, ∀ u : Fin n → ℝ,
      total (fun _ => cutoff soft (universal n)) u ≤
        factor (universal n) * (1+oracle u)) ∧
    Tendsto (fun n : ℕ => optimum n / (2*Real.log (n:ℝ))) atTop (𝓝 1) := by
  refine ⟨fun _ hn soft => oracle_bound soft (Real.sqrt_nonneg _) (universal_eq hn).2,?_⟩
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha := universal_top
  have h₁ : Tendsto (fun n => 1/universal n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ha
  have h₂ : Tendsto (fun n => 2/√(universal n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp ha)
  have h₃ : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have hu : Tendsto (fun n => 1+(1/universal n)^2) atTop (𝓝 1) := by
    simpa using ((h₁.pow 2).const_add 1)
  have hl : Tendsto (fun n : ℕ => bottom n (universal n)) atTop (𝓝 1) := by
    have h₀ : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa [bottom] using! (((h₀.sub h₁).pow 2).mul ((h₀.sub h₂).pow 2)).div
      ((h₀.add h₃).add h₁) (by norm_num)
  have hs : ∀ᶠ n : ℕ in atTop, bottom n (universal n) ≤ optimum n / (2*Real.log (n:ℝ)) ∧
      optimum n / (2*Real.log (n:ℝ)) ≤ 1+(1/universal n)^2 := by
    filter_upwards [eventually_gt_atTop 0,ha.eventually (eventually_ge_atTop 4)] with n hn' ht
    rw [← (universal_eq hn').1]
    exact squeeze_risk ht (universal_eq hn').2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)

variable {σ : ℝ} {n : ℕ}

def standardized (σ : ℝ) (D : ℝ → ℝ) (x : ℝ) := D (σ*x) / σ

def noiseLoss (σ : ℝ) (D : ℝ → ℝ) (u z : ℝ) :=
  phi 0 z * (D (u+σ*z)-u)^2

def sequenceRisk (σ : ℝ) (δ : Fin n → ℝ → ℝ) (u : Fin n → ℝ) :=
  ∑ i, ∫ z, noiseLoss σ (δ i) (u i) z

def projectionRisk (σ : ℝ) (u : Fin n → ℝ) := ∑ i, min ((u i)^2) (σ^2)

def attainable (σ : ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∃ δ : Fin n → ℝ → ℝ, (∀ i, Measurable (δ i) ∧
    ∀ x, Integrable (noiseLoss σ (δ i) x)) ∧
    ∀ u, sequenceRisk σ δ u ≤ B*(σ^2+projectionRisk σ u)

theorem noise_scale (hs : 0 < σ) (D : ℝ → ℝ) (v z : ℝ) :
    noiseLoss σ D (σ*v) z = σ^2*loss (standardized σ D) v (v+z) := by
  rw [noiseLoss,loss,standardized,shift_zero v,add_sub_cancel_left,mul_add]
  field_simp

theorem finite_iff (hs : 0 < σ) (D : ℝ → ℝ) :
    (Measurable D ∧ ∀ x, Integrable (noiseLoss σ D x)) ↔ Admissible (standardized σ D) := by
  constructor
  · rintro ⟨hd,hi⟩
    refine ⟨(hd.comp (measurable_const.mul measurable_id)).div_const _,fun v => ?_⟩
    have h := ((hi (σ*v)).comp_sub_right v).const_mul (σ^2)⁻¹
    apply h.congr
    filter_upwards with z
    rw [noise_scale hs,add_sub_cancel,inv_mul_cancel_left₀ (by positivity)]
  rintro ⟨hd,hi⟩
  have h : D = fun x => σ * standardized σ D (x/σ) := by
    funext x
    simp only [standardized,mul_div_cancel₀ _ hs.ne']
  refine ⟨h.symm ▸ (measurable_const.mul (hd.comp (measurable_id.div_const σ))),fun x => ?_⟩
  generalize hv : x/σ = v
  rw [show x = σ*v by rw [← hv,mul_div_cancel₀ _ hs.ne']]
  apply ((hi v).comp_add_left v).const_mul (σ^2) |>.congr
  filter_upwards with z
  exact (noise_scale hs D v z).symm

theorem sequence_scale (hs : 0 < σ) (δ : Fin n → ℝ → ℝ) (v : Fin n → ℝ) :
    sequenceRisk σ δ (fun i => σ*v i) = σ^2 * total (fun i => standardized σ (δ i)) v := by
  unfold sequenceRisk total
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [noise_scale hs]
  rw [integral_const_mul,integral_add_left_eq_self,risk]

theorem projection_scale (v : Fin n → ℝ) :
    projectionRisk σ (fun i => σ*v i) = σ^2 * oracle v := by
  unfold projectionRisk oracle
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow,mul_min_of_nonneg _ _ (sq_nonneg σ),mul_one]

theorem bounds_iff (hs : 0 < σ) (δ : Fin n → ℝ → ℝ) (B : ℝ) :
    (∀ u, sequenceRisk σ δ u ≤ B*(σ^2+projectionRisk σ u)) ↔
    ∀ v, total (fun i => standardized σ (δ i)) v ≤ B*(1+oracle v) := by
  have he (v : Fin n → ℝ) : B*(σ^2 + projectionRisk σ (fun i => σ*v i)) =
      σ^2*(B*(1+oracle v)) := by rw [projection_scale]; ring
  constructor
  · intro h v
    have hi := h (fun i => σ*v i)
    rw [sequence_scale hs,he] at hi
    exact le_of_mul_le_mul_left hi (by positivity)
  intro h u
  let v := fun i => u i / σ
  have hh : u = fun i => σ*v i := by funext i; exact (mul_div_cancel₀ _ hs.ne').symm
  rw [hh,sequence_scale hs,he]
  exact mul_le_mul_of_nonneg_left (h v) (sq_nonneg σ)

theorem attainable_iff (hs : 0 < σ) (n : ℕ) (B : ℝ) :
    attainable σ n B ↔ feasible n B := by
  constructor
  · rintro ⟨δ,ha,hb⟩
    exact ⟨_,fun i => (finite_iff hs _).mp (ha i),(bounds_iff hs _ _).mp hb⟩
  rintro ⟨δ,ha,hb⟩
  let D := fun i x => σ*δ i (x/σ)
  have he (i) : standardized σ (D i) = δ i := by
    funext x
    simp [standardized,D,hs.ne']
  refine ⟨D,fun i => (finite_iff hs _).mpr ?_,(bounds_iff hs _ _).mpr ?_⟩
  · rw [he]; exact ha i
  simpa only [he] using hb

theorem scale_cutoff (hs : 0 < σ) (soft : Bool) (t : ℝ) :
    standardized σ (cutoff soft (σ*t)) = cutoff soft t := by
  funext x
  simp only [standardized,cutoff,abs_mul,abs_of_pos hs,mul_le_mul_iff_right₀ hs,
    mul_nonneg_iff_of_pos_left hs]
  split_ifs <;> field_simp
  ring

-- claim: G1-t3-6@2
/-- The finite comparison and the limiting minimax factor at every
positive Gaussian scale. Risk uses the actual observations u + σz. -/
theorem minimax (hs : 0 < σ) :
    (∀ n : ℕ, 0 < n → ∀ soft : Bool, ∀ u : Fin n → ℝ,
      sequenceRisk σ (fun _ => cutoff soft (σ*universal n)) u ≤
        (2*Real.log (n:ℝ)+1)*(σ^2+projectionRisk σ u)) ∧
    Tendsto (fun n : ℕ => sInf {B | attainable σ n B} / (2*Real.log (n:ℝ)))
      atTop (𝓝 1) := by
  constructor
  · intro n hn soft
    apply (bounds_iff hs _ _).mpr
    simp only [scale_cutoff hs]
    have h := normalized_minimax.1 n hn soft
    rwa [factor,(universal_eq hn).1] at h
  simpa only [optimum,attainable_iff hs] using normalized_minimax.2

#print axioms normalized_minimax
#print axioms minimax

end NonLocalLib.Application.G1.Threshold
