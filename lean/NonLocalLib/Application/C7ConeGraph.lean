module

public import NonLocalLib.Application.C7InteriorTheorem
public import NonLocalLib.Application.C7Forms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · two coordinates for the same projected energy

The pair coordinates are (x+z,x). Shearing the product measure preserves
volume. Thus the graph used for existence realizes exactly the translated
projected energy used for the interior estimate, including singular kernels.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open C7Graph C7Weighted C7Fubini Interior
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {s b : ℝ} {k : E → ℝ} {Ω : Set E}

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)

/-- Endpoint representation of a translation-invariant kernel. -/
def pairData (Ω : Set E) (k : E → ℝ) : Data E E :=
  ⟨Ω, fun p => k (p.1 - p.2), 0, 0, axis⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem pair_projection (Ω : Set E) (k : E → ℝ) (u : E → E) (z x : E) :
    (pairData Ω k).inc u (z + x, x) = projected u z x := by
  simp [Data.inc, pairData, axis, projected, add_comm z x]

theorem pair_meas (Ω : Set E) (hm : Measurable k) (u : Fields E E) :
    Measurable ((pairData Ω k).grad (pairData Ω k).k u) := by
  have hu := (Lp.stronglyMeasurable u).measurable
  unfold Data.grad Data.inc
  simp only [pairData]
  have ha := measurable_axis (E := E)
  fun_prop

theorem pair_integral (Ω : Set E) (K : Law s b k) (u : Fields E E) :
    (∫⁻ p, ENNReal.ofReal (((pairData Ω k).grad (pairData Ω k).k u p) ^ 2) ∂ν) =
      energy (coneCost k u) := by
  let d := pairData Ω k
  have h : Measurable (fun p => ENNReal.ofReal ((d.grad d.k u p) ^ 2)) :=
    ((pair_meas Ω K.meas u).pow_const _).ennreal_ofReal
  have mp := measurePreserving_add_prod (volume : Measure E) (volume : Measure E)
  rw [← mp.lintegral_comp h]
  refine (lintegral_prod _ (h.comp mp.measurable).aemeasurable).trans ?_
  unfold energy
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro x
  change ENNReal.ofReal ((Real.sqrt (k (z + x - x)) * (pairData Ω k).inc u (z + x, x)) ^ 2) = _
  rw [add_sub_cancel_right, pair_projection, mul_pow, Real.sq_sqrt (K.nn _)]
  rfl

theorem test_iff_graph (Ω : Set E) (K : Law s b k) (u : Fields E E) :
    Test Ω k u ↔ Supported Ω u ∧
      MemLp ((pairData Ω k).grad (pairData Ω k).k u) 2 ν := by
  rw [Test]
  apply and_congr_right
  intro _
  have m := pair_meas Ω K.meas u
  rw [memLp_two_iff_integrable_sq m.aestronglyMeasurable, Integrable,
    and_iff_right (m.pow_const 2).aestronglyMeasurable,
    hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _),
    pair_integral Ω K, lt_top_iff_ne_top]

theorem as_test (K : Law s b k) (u : (pairData Ω k).space) :
    Test Ω k ((pairData Ω k).state u) :=
  (test_iff_graph Ω K _).mpr ⟨(pairData Ω k).outside u,
    (memLp_congr_ae ((pairData Ω k).field_eq u)).mp (Lp.memLp _)⟩

theorem as_pair (K : Law s b k) (u : Fields E E) (hu : Test Ω k u) :
    ∃ v : (pairData Ω k).space, (pairData Ω k).state v = u := by
  obtain ⟨out, h⟩ := (test_iff_graph Ω K u).mp hu
  exact ⟨⟨WithLp.toLp 2 (u, h.toLp _), out, h.coeFn_toLp⟩, rfl⟩

/-- Integral in endpoints equals the shifted double integral. -/
theorem form_transfer (K : Law s b k) (u v : (pairData Ω k).space) :
    ⟪(pairData Ω k).field u, (pairData Ω k).field v⟫ =
      form k ((pairData Ω k).state u) ((pairData Ω k).state v) := by
  let d := pairData Ω k
  let M : E × E → ℝ := C7Forms.elastic d (d.state u) (d.state v)
  have hk : ∀ p, 0 ≤ d.k p := fun p => K.nn _
  have eq := C7Forms.elastic_eq hk u v
  have hm : Integrable M ν := (L2.integrable_inner (𝕜 := ℝ) (d.field u) (d.field v)).congr eq
  let e : E × E ≃ᵐ E × E :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd }
  have mp : MeasurePreserving e ν ν := measurePreserving_add_prod _ _
  have tr : Integrable (M ∘ e) ν := (mp.integrable_comp hm.aestronglyMeasurable).mpr hm
  rw [L2.inner_def, integral_congr_ae eq]
  refine (mp.integral_comp' M).symm.trans ((integral_prod _ tr).trans ?_)
  unfold form
  apply integral_congr_ae
  filter_upwards with z
  rw [bond_inner, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change k (z + x - x) * (pairData Ω k).inc _ (z + x, x) *
    (pairData Ω k).inc _ (z + x, x) = _
  rw [add_sub_cancel_right, pair_projection, pair_projection, mul_assoc]

theorem weak_transfer (K : Law s b k) (u v : (pairData Ω k).space) :
    weak k ((pairData Ω k).state u) ((pairData Ω k).state v) =
      (1 / 2 : ℝ) * ⟪(pairData Ω k).field u, (pairData Ω k).field v⟫ := by
  rw [form_transfer K]
  simp_rw [weak, form, bond_inner, integral_const_mul]

end NonLocalLib.Application.C7
