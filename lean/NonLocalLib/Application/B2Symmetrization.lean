module

public import NonLocalLib.Application.B2Rows
import Mathlib.Tactic.Ring

/-!
# B2 · Both endpoints of the heterogeneous weak form

The second endpoint contributes its own horizon. Swap the two coordinates of the product measure before integrating the normalized row. This operation is justified by an absolute integral bound.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B2

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open Directional Isotropic Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E → ℝ} {M N : ℝ}
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ}

open scoped Gradient

variable {Ω : Set E} {r : E → ℝ} {q : E → ℝ → ℝ} {δ : ℝ}

abbrev reg (Ω : Set E) := (volume : Measure E).restrict Ω

theorem Rows.finite (h : Rows Ω r q δ) : IsFiniteMeasure (reg Ω) :=
  ⟨by rw [reg,Measure.restrict_apply_univ]; exact h.bounded.measure_lt_top⟩

theorem Rows.product (h : Rows Ω r q δ) (b : SmoothBound u M) (c : SmoothBound v N) :
    Integrable (Function.uncurry (single q u v)) ((reg Ω).prod (reg Ω)) := by
  let _ := h.finite
  have hu := b.smooth.continuous
  have hv := c.smooth.continuous
  have hm : Measurable (fun p : E × E => q p.1 ‖p.2-p.1‖) :=
    h.kernel.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst).norm)
  have hs : Measurable (Function.uncurry (single q u v)) := by
    unfold Function.uncurry single
    exact hm.mul (by fun_prop)
  apply (integrable_prod_iff hs.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) h.domain.measurableSet] with x hx
    exact (h.single_int hx b c).1.integrableOn
  apply (integrable_const (4 * M * N * (finrank ℝ E:ℝ))).mono'
    hs.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) h.domain.measurableSet] with x hx
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (h.single_int hx b c).2

theorem Rows.symmetric (h : Rows Ω r q δ) (b : SmoothBound u M) (c : SmoothBound v N) :
    Integrable (density q u v) ((reg Ω).prod (reg Ω)) ∧
      form Ω q u v = ∫ x in Ω, ∫ y in Ω, single q u v x y := by
  let F := Function.uncurry (single q u v)
  have hf : Integrable F ((reg Ω).prod (reg Ω)) := h.product b c
  have hg : Integrable (fun p => F p.swap) ((reg Ω).prod (reg Ω)) := hf.swap
  have he : density q u v = fun p => (F p + F p.swap) / 2 := by
    funext p
    rcases p with ⟨x,y⟩
    simp only [density,B2.kernel,F,Function.uncurry,single,Prod.swap_prod_mk]
    rw [norm_sub_rev x y]
    ring
  refine ⟨by rw [he]; exact (hf.add hg).div_const 2,?_⟩
  rw [form,he,integral_div,integral_add hf hg,integral_prod_swap F,
    integral_prod _ hf]
  change ((∫ x in Ω, ∫ y in Ω, single q u v x y) +
    (∫ x in Ω, ∫ y in Ω, single q u v x y)) / 2 = _
  ring

theorem Rows.profile_rate (h : Rows Ω r q δ) (b : SmoothBound u M) (c : SmoothBound v N)
    {x : E} (hx : x ∈ Ω) :
    |(∫ y in Ω, single q u v x y) - ⟪∇ u x,∇ v x⟫| ≤
      2 * M * N * r x ^ 2 * finrank ℝ E := by
  rw [h.single_eq hx]
  exact row_rate (h.radial x hx) b c ((h.radius x hx).2.1.trans h.small)
    (fun s hs => h.ends x hx s hs.le) x

#print axioms Rows.symmetric
#print axioms Rows.profile_rate

end NonLocalLib.Application.B2
