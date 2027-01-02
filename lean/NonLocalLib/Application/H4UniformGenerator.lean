module

public import NonLocalLib.Application.H4FifthHeatUniqueness
public import NonLocalLib.Application.H4FifthHeatInterior
import Mathlib.Tactic.Ring

/-! A spatial generator derivative in the uniform norm, derived from the ordinary heat spectrum. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Core.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β t : ℝ}
open Real Modes
namespace Unique
variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D]
    {ν : Measure D} [IsFiniteMeasure ν]
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)} {φ : ℕ → C(D,ℝ)}
    {u d : ℝ × D → ℝ} {μ : ℕ → ℝ}
    {g y : C(D,ℝ)} {T : ℝ → Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν}

/-- A right derivative of continuous representatives of the heat orbit
in the spatial supremum norm. The embedding fixes each representative. -/
def UniformGenerator (T : ℝ → Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) (x v : C(D,ℝ)) : Prop :=
  ∃ F : ℝ → C(D,ℝ), F 0 = x ∧ HasDerivWithinAt F v (Ici 0) 0 ∧
    ∀ r ≥ 0, embed ν (F r) = T r (embed ν x)

variable {x v : C(D,ℝ)}

-- claim: H4-t3-6@2
/-- Uniform differentiability implies the L² graph identity. -/
theorem UniformGenerator.graph_value (h : UniformGenerator T x v) :
    graph T (embed ν x) (embed ν v) := by
  obtain ⟨F,_,hd,he⟩ := h
  have H := (embed ν).hasFDerivAt.comp_hasDerivWithinAt 0 hd
  exact H.congr_of_mem (fun r hr => (he r hr).symm) self_mem_Ici

namespace HeatData
variable [SecondCountableTopology D] [ν.IsOpenPosMeasure]
variable (k : HeatData T B φ μ g y)
include k

-- claim: H4-t3-6@2
/-- A continuous ℓ¹ packet for the proposed derivative upgrades the
generator relation. Only its heat orbit is expanded. Integration then
recovers the orbit of the original state, uniformly up to time zero. -/
theorem upgrade (hx : graph T (embed ν x) (embed ν v))
    {F : D → V} (hF : Continuous F) (hc : ∀ n z, F z n = coefficient B n v * φ n z) :
    UniformGenerator T x v := by
  have hμ := k.input.data.nonneg
  have hheat : Continuous (fun p : ℝ × V => heatFlow μ hμ p.1 p.2) := by
    apply joint_multiplier (multiplier_bound hμ)
    intro n
    unfold multiplier
    fun_prop
  let Y : ℝ → C(D,ℝ) := fun r =>
    ⟨fun z => total (heatFlow μ hμ r (F z)),
     total.continuous.comp ((heatFlow μ hμ r).continuous.comp hF)⟩
  have hY : Continuous Y := ContinuousMap.continuous_of_continuous_uncurry _
    (total.continuous.comp (hheat.comp (continuous_fst.prodMk (hF.comp continuous_snd))))
  have hy (r : ℝ) (hr : 0 ≤ r) : embed ν (Y r) = T r (embed ν v) := by
    apply k.heat.diagonal.complete
    intro n
    rw [k.heat.diagonal.eigen r hr n (embed ν v)]
    change coefficient B n (Y r) = exp (-μ n*r) * coefficient B n v
    apply k.modes.series_test n (g:=Y r) ((heatFlow μ hμ r).continuous.comp hF) (fun _ => rfl)
      (c:=fun n => exp (-μ n*r) * coefficient B n v)
    intro i z
    simp only [Function.comp_apply,component_nonneg hμ _ hr,hc,mul_assoc]
  have hzero : Y 0 = v := by
    apply ContinuousMap.toLp_injective (p:=2) (μ:=ν) (𝕜:=ℝ)
    exact (hy 0 le_rfl).trans (k.heat.action.start _)
  refine ⟨fun r => prim Y r + x, by simp [prim], ?_, ?_⟩
  · have hh := (prim_deriv hY 0).add_const x
    rw [hzero] at hh
    exact hh.hasDerivWithinAt
  intro r hr
  symm
  rw [map_add,← sub_eq_iff_eq_add,
    k.heat.diagonal.primitive hr (k.heat.diagonal.projected hx)]
  rw [prim,prim,← (embed ν).intervalIntegral_comp_comm (hY.intervalIntegrable _ _)]
  symm
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hr] at ht
  exact hy t ht.1

#print axioms upgrade

end HeatData

namespace UniformGenerator
#print axioms graph_value
end UniformGenerator

end Unique
end NonLocalLib.Application.H4.Fifth
