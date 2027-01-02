module

public import NonLocalLib.Application.P5CollarDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · Compactness as the collar vanishes

Mengesha and Du (2014), proof of Theorem 5.4. Bounded energies
at different scales imply relative compactness in the common displacement
space. Weak limits are selected there, without comparing graph norms at
different horizons. The conclusion does not identify the limiting trace.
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

theorem comparison_radius (d : ℕ) (L : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ D, 0 < D ∧ D ≤ 1 ∧ (d:ℝ) * (4 * price d D * L) < ε^2 / 4 := by
  have h : Tendsto (fun D : ℝ => (d:ℝ) * (4 * price d D * L)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun D : ℝ => D) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [price,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] using
      ((((h0.pow 2).mul_const ((2:ℝ)^(d+2))).const_mul 4).mul_const L).const_mul (d:ℝ)
  have hp : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  have hl : ∀ᶠ D : ℝ in 𝓝[>] 0, D ≤ 1 := nhdsWithin_le_nhds (ge_mem_nhds one_pos)
  exact (hp.and (hl.and (h.eventually (gt_mem_nhds (by positivity : 0 < ε^2/4))))).exists

-- claim: P5-result-7@2
/-- Moving-horizon compactness. The vanishing collar is allowed to
change at every index. No fixed interior subset or assumed compact
embedding is needed. -/
theorem shrinking_compact [NeZero d] (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : Density d g) (ha : Shape g) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (u : ℕ → H Ω) {L M : ℝ} (he : ∀ n, Budget Ω g (r n) L (u n))
    (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ v : H Ω, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) := by
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : IsFiniteMeasure (fieldMeasure Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨v,φ,hφ,_,hw⟩ := Trajectory.weak_subsequence u hu
  suffices h : CauchySeq (u ∘ φ) by
    obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete h
    exact ⟨f,φ,hφ,hf⟩
  rw [Metric.cauchySeq_iff']
  by_contra! hcau
  obtain ⟨ε,hε,hbad⟩ := hcau
  choose a ha' hdist using hbad
  have ht : Tendsto a atTop atTop := tendsto_atTop_mono ha' tendsto_id
  let y (n : ℕ) := u (φ (a n)) - u (φ n)
  have hn (n : ℕ) : ‖y n‖ ≤ M+M :=
    (norm_sub_le _ _).trans (add_le_add (hu _) (hu _))
  have hweak : WeakZero y := by
    intro z
    simp only [y,inner_sub_left]
    simpa only [Function.comp_apply,sub_self] using ((hw z).comp ht).sub (hw z)
  obtain ⟨D,hD,h₁,hsmall⟩ := comparison_radius d L hε
  obtain ⟨hme,hp,hi,hm⟩ := unit_moment hg hD h₁
  obtain ⟨B,w,hb'⟩ := minorant_exists hme hp hi.locallyIntegrable
    (show 0 < innerMoment d (leading d g D) D from hm.symm ▸ one_pos)
  have hc := (hb'.rows.mixed_limit hn hweak hn).const_mul (2 * (d:ℝ))
  rw [mul_zero] at hc
  have hl := (hr.comp hφ.tendsto_atTop).eventually (ge_mem_nhds hD)
  obtain ⟨n,⟨h₁',h₂'⟩,hcross⟩ := ((hl.and (ht.eventually hl)).and
    (hc.eventually (gt_mem_nhds (by positivity : 0 < ε^2 / 4)))).exists
  have h := (he (φ (a n))).difference (he (φ n)) hΩ hg ha hb' h₂' h₁' hm
  have hb'' : ε ≤ ‖y n‖ := by
    have h' := hdist n
    rwa [dist_eq_norm] at h'
  change 1/2 * ‖y n‖^2 ≤ (d:ℝ) * (4 * price d D * L + 2 *
    ∫ p, mixed (projector w) (y n) (y n) p ∂(fieldMeasure Ω).prod (fieldMeasure Ω)) at h
  linarith only [h,hcross,hsmall,pow_le_pow_left₀ hε.le hb'' 2]

#print axioms shrinking_compact

-- claim: P5-result-7@2
/-- Each sequence of displacements in the varying constrained spaces
with bounded leading energy has a strongly convergent subsequence. -/
theorem collar_sequence [NeZero d] (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : Density d g) (ha : Shape g) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hp : ∀ n, 0 < r n) (hl : ∀ n, r n ≤ 1)
    (z : ∀ n, State Ω (inset Ω (r n)) (leading d g (r n))) {L : ℝ}
    (he : ∀ n, energy (leading d g (r n)) (J Ω _ _ (z n)) ≤ L) :
    ∃ v : H Ω, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => J Ω _ _ (z (φ n))) atTop (𝓝 v) := by
  let u (n : ℕ) := J Ω _ _ (z n)
  have h (n : ℕ) : Budget Ω g (r n) L (u n) := by
    obtain ⟨hm,hn,_⟩ := unit_moment hg (hp n) (hl n)
    exact ⟨hp n,(stays (z n)).confined,energy_finite hm hn (z n).val,he n⟩
  have hn (n : ℕ) : ‖u n‖ ≤ Real.sqrt (uniformBound d Ω * L) := by
    apply Real.le_sqrt_of_sq_le
    exact (uniform_poincare hΩ hb hg (hp n) (hl n) (z n)).trans
      (mul_le_mul_of_nonneg_left (he n) (by unfold uniformBound; positivity))
  exact shrinking_compact hΩ hb hg ha hr u h hn

#print axioms collar_sequence

end NonLocalLib.Application.P5
