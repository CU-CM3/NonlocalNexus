module

public import NonLocalLib.Application.E5EnergyPairUnique
public import NonLocalLib.Core.PositiveHolderJump
import Mathlib.Tactic.Positivity
public import NonLocalLib.Application.E5FifthStrips

/-! Positive-time Hölder regularity and its precise obstruction at time zero. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Fifth
open MeasureTheory Filter Topology Real Set Module
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Core ImplicitFlow ContractiveExtension
open E5Harmonic E5Physical E5Raw E6Continue E6Continue.Spectral E6TimePairing
open E6Continue.Distribution
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m : ℝ} {f g : State E} {U V : ℝ≥0 → State E}
    {W Z : ℝ → Dir E}

-- claim: E5-t5-3@2
/-- A bounded, nonnegative, integrable datum giving a solution with
no spatial Hölder constant uniform over all positive times. -/
theorem indicator_solution (hm : 0 < m) :
    ∃ (f : State ℝ) (U : ℝ≥0 → State ℝ),
      0 ≤ f ∧ MemLp (⇑f) ⊤ volume ∧
      (⇑f =ᵐ[volume] (Ioo (0:ℝ) 1).indicator (fun _ => (1:ℝ))) ∧
      EnergyPath m f U ∧ (∀ t, 0 ≤ U t) ∧
      (∀ t, eLpNorm (⇑(U t)) ⊤ volume ≤ eLpNorm (⇑f) ⊤ volume) ∧
      ∀ u : ℝ≥0 → ℝ → ℝ, (∀ t > (0:ℝ≥0), u t =ᵐ[volume] U t) →
        ∀ α > (0:ℝ), ∀ C : ℝ, ¬ ∀ t > (0:ℝ≥0), ∀ x y,
          dist (u t x) (u t y) ≤ C * dist x y ^ α := by
  have h₁ : MemLp ((Ioo (0:ℝ) 1).indicator (fun _ => (1:ℝ))) 1 volume :=
    memLp_indicator_const _ measurableSet_Ioo.nullMeasurableSet _ (Or.inr measure_Ioo_lt_top.ne)
  let f : State ℝ := h₁.toLp _
  have he : ⇑f =ᵐ[volume] (Ioo (0:ℝ) 1).indicator (fun _ => (1:ℝ)) := h₁.coeFn_toLp
  have hf : MemLp (⇑f) ⊤ volume := (memLp_congr_ae he).mpr
    ((memLp_top_const _).indicator measurableSet_Ioo.nullMeasurableSet)
  have h₀ : 0 ≤ f := by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [he] with x hx
    rw [hx]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  obtain ⟨U,_,hu,_,hb,_⟩ := canonical_energy_pair hm hf
  have hn : ∀ t, 0 ≤ U t := by
    let p : powers ℝ := ⟨m, by simpa [powers] using hm⟩
    have hsame : Realizes p.val f U U :=
      ⟨hu.weak,Eventually.of_forall fun _ _ => rfl,
        fun _ hw => transfer (U := U) (V := U) (Eventually.of_forall fun _ _ => rfl) hw⟩
    obtain ⟨_,_,hr⟩ := trace_properties p
    obtain ⟨V,hv,_,_,v,_,hs⟩ := hr f hf h₀ U hu.1
    have hvu := (realizes (E5Harmonic.positive p) hf hu.1).unique hv hsame
    subst V
    intro t
    rcases (show (0:ℝ≥0) ≤ t from bot_le).eq_or_lt with ht|ht
    · rw [← ht,hu.1.initial]
      exact h₀
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [(hs t ht).1] with x hx
    rw [← hx]
    exact ((hs t ht).2 x).1
  refine ⟨f,U,h₀,hf,he,hu,hn,hb,?_⟩
  intro u h α ha C hc
  let r := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hp : ∀ n, 0 < (r n).toNNReal := fun n => Real.toNNReal_pos.mpr (by unfold r; positivity)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun n => U (r n).toNNReal) atTop (𝓝 f) := by
    simpa only [Function.comp_def, Real.toNNReal_zero, hu.1.initial] using hu.1.start.tendsto.comp hr
  exact PositiveHolder.no_uniform_jump (C := C) (w := fun n => u (r n).toNNReal) ha he hl
    (fun n => h _ (hp n)) (fun n => hc _ (hp n))

-- claim: E5-t5-3@2
/-- Every bounded positive trace has a unique continuous spatial
representative at each positive time and a common strip exponent. -/
theorem sharp_strips (p : powers E) :
    (∀ m : ℝ, 0 < m →
      ∃ (f : State ℝ) (U : ℝ≥0 → State ℝ),
        0 ≤ f ∧ MemLp (⇑f) ⊤ volume ∧
        (⇑f =ᵐ[volume] (Ioo (0:ℝ) 1).indicator (fun _ => (1:ℝ))) ∧
        EnergyPath m f U ∧ (∀ t, 0 ≤ U t) ∧
        (∀ t, eLpNorm (⇑(U t)) ⊤ volume ≤ eLpNorm (⇑f) ⊤ volume) ∧
        ∀ u : ℝ≥0 → ℝ → ℝ, (∀ t > (0:ℝ≥0), u t =ᵐ[volume] U t) →
          ∀ α > (0:ℝ), ∀ C : ℝ, ¬ ∀ t > (0:ℝ≥0), ∀ x y,
            dist (u t x) (u t y) ≤ C * dist x y ^ α) ∧
    ∃ α ∈ Ioo (0:ℝ) 1, ∀ (f : State E) U, EnergyTrace p.val f U →
      ∀ B : ℝ≥0∞, B < ⊤ →
      (∀ᵐ t : ℝ, 0 < t → 0 ≤ U t.toNNReal ∧ eLpNorm (⇑(U t.toNNReal)) ⊤ volume ≤ B) →
      ∃ V, Realizes p.val f U V ∧ ∃ u : ℝ≥0 → E → ℝ, E5Parabolic.OnStrips α u ∧
        ∀ t > (0:ℝ≥0), u t =ᵐ[volume] V t ∧ Continuous (u t) ∧
          ∀ v : E → ℝ, Continuous v → v =ᵐ[volume] V t → v = u t := by
  refine ⟨fun _ hm => indicator_solution hm,?_⟩
  obtain ⟨α,hα,hr⟩ := trace_holder p
  refine ⟨α,hα,?_⟩
  intro f U h B hB hb
  obtain ⟨V,hv,u,hreg,he⟩ := hr f U h B hB hb
  refine ⟨V,hv,u,hreg,?_⟩
  intro t ht
  obtain ⟨_,_,hc⟩ := hreg t ht
  have H := PositiveHolder.slice hα.1 (hc t t le_rfl le_rfl)
  exact ⟨he t ht,H,fun v hv hev => Measure.eq_of_ae_eq (hev.trans (he t ht).symm) hv H⟩

#print axioms indicator_solution
#print axioms sharp_strips

end NonLocalLib.Application.E5Fifth
