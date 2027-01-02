module

public import NonLocalLib.Application.P1Cut
public import NonLocalLib.Application.P1
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-!
# P1 · Regional force balance at a displacement jump

Equations (1)–(5), Silling (2000), p. 177. We use a Lebesgue integral
with an explicit majorant in bond coordinates. This permits an actual
jump across a plane. No solution of the evolution equation is claimed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P1

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

open Function

def pair (f : E → E → E) (u : E → E) (x y : E) := f (u y - u x) (y - x)

def jump (n : E →L[ℝ] ℝ) (a x : E) : E := if 0 < n x then a else 0

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem jump_discontinuous (n : E →L[ℝ] ℝ) (a w : E) (ha : a ≠ 0) (hw : n w = 1) :
    ¬ ContinuousAt (jump n a) 0 := by
  intro hc
  have h : Tendsto (fun t : ℝ => t • w) (𝓝[>] 0) (𝓝 0) := by
    have hs : Continuous (fun t : ℝ => t • w) := by fun_prop
    simpa only [zero_smul] using (hs.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have eq : (fun t : ℝ => jump n a (t • w)) =ᶠ[𝓝[>] 0] fun _ => a := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    simp [jump,hw,ht']
  have he := tendsto_nhds_unique ((hc.tendsto.comp h).congr' eq) tendsto_const_nhds
  exact ha (by simpa [jump] using he.symm)

-- claim: P1-result-1@2
/-- For every bounded measurable displacement, the actual regional
force exists at every base point, equals the translated bond integral
and satisfies a uniform bound. This includes a half-space displacement
that has no derivative at zero. -/
theorem regional_force (μ : Measure E) [μ.IsAddRightInvariant] [μ.IsAddLeftInvariant]
    (Ω : Set E) (hΩ : MeasurableSet Ω) (f : E → E → E) (hf : Measurable (uncurry f))
    (B : ℝ) (G : E → ℝ) (hi : Integrable G μ) (hg : ∀ z, 0 ≤ G z)
    (hm : ∀ η z, ‖η‖ ≤ 2 * B → ‖f η z‖ ≤ G z) :
    (∀ u : E → E, Measurable u → (∀ y, ‖u y‖ ≤ B) → ∀ x,
      IntegrableOn (pair f u x) Ω μ ∧
      (∫ y in Ω, pair f u x y ∂μ) =
        ∫ z in {z | x + z ∈ Ω}, f (u (x + z) - u x) z ∂μ ∧
      ‖∫ y in Ω, pair f u x y ∂μ‖ ≤ ∫ z, G z ∂μ) ∧
    ∀ (n : E →L[ℝ] ℝ) (a w : E), a ≠ 0 → ‖a‖ ≤ B → n w = 1 →
      ¬ DifferentiableAt ℝ (jump n a) 0 ∧ ∀ x, IntegrableOn (pair f (jump n a) x) Ω μ := by
  have reg (u : E → E) (hu : Measurable u) (hb : ∀ y, ‖u y‖ ≤ B) (x : E) :
      IntegrableOn (pair f u x) Ω μ ∧
      (∫ y in Ω, pair f u x y ∂μ) =
        ∫ z in {z | x + z ∈ Ω}, f (u (x + z) - u x) z ∂μ ∧
      ‖∫ y in Ω, pair f u x y ∂μ‖ ≤ ∫ z, G z ∂μ := by
    have meas : Measurable (pair f u x) :=
      hf.comp ((hu.sub (measurable_const (a:=u x))).prodMk
        (measurable_id.sub (measurable_const (a:=x))))
    have bd (y : E) : ‖pair f u x y‖ ≤ G (y - x) :=
      hm _ _ (by linarith [norm_sub_le (u y) (u x),hb y,hb x])
    refine ⟨((hi.comp_sub_right x).mono' meas.aestronglyMeasurable
      (ae_of_all _ bd)).integrableOn,?_,?_⟩
    · have hS : MeasurableSet {z | x + z ∈ Ω} :=
        (measurable_const.add measurable_id) hΩ
      rw [← integral_indicator hΩ, ← integral_indicator hS,
        ← integral_add_left_eq_self (μ:=μ) (Ω.indicator (pair f u x)) x]
      apply integral_congr_ae
      filter_upwards with z
      simp [indicator,pair]
    · rw [← integral_indicator hΩ,← integral_sub_right_eq_self (μ:=μ) G x]
      apply norm_integral_le_of_norm_le (hi.comp_sub_right x)
      filter_upwards with y
      by_cases hy : y ∈ Ω
      · rw [indicator_of_mem hy]
        exact bd _
      rw [indicator_of_notMem hy,norm_zero]
      exact hg _
  refine ⟨reg,?_⟩
  intro n a w ha hb hw
  have h₁ : Measurable (jump n a) :=
    measurable_const.ite (measurableSet_lt measurable_const n.continuous.measurable) measurable_const
  have h₂ (y : E) : ‖jump n a y‖ ≤ B := by
    unfold jump
    split
    · exact hb
    rw [norm_zero]
    exact (norm_nonneg _).trans hb
  exact ⟨fun h => jump_discontinuous n a w ha hw h.continuousAt,
    fun x => (reg _ h₁ h₂ x).1⟩

#print axioms regional_force

end NonLocalLib.Application.P1
