module

public import NonLocalLib.Application.H4FifthSineOriginalFourth
public import NonLocalLib.Application.H4FifthSineOriginalFormula

/-! A common classical interval solution for the two equations, with genuine Brownian motions. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Core.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes NonLocalLib.Application.H4.Fifth.Unique
namespace Interval
namespace Sine
variable {M : ℝ} {ν : Measure (Icc 0 M)} [IsFiniteMeasure ν]
open Stop ProbabilityTheory
variable {Ξ : Type*} [MeasurableSpace Ξ] {R : Measure Ξ} [IsProbabilityMeasure R]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β : ℝ} {hM : 0 < M}
    {g : C(Icc 0 M,ℝ)} {v : Icc 0 M → ℝ}

namespace Datum
variable (a : Datum hM ν g v) {W : Type*} [MeasurableSpace W]
    {Q : Measure W} [IsProbabilityMeasure Q]
include a

-- claim: H4-t3-1@2
/-- On an interval, no heat spectrum or deterministic transition
formula has to be supplied. No clock density is needed for averaging. -/
theorem interval_average (H : Stable P U β) :
    ∃ u d : ℝ × Icc 0 M → ℝ, Wave β u d ∧ FractionalProblem hM ν β g u d ∧
      (∀ u' d', FractionalProblem hM ν β g u' d' →
        ∀ r > 0, ∀ w, u' (r,w) = u (r,w)) ∧
      ∀ z : Icc 0 M, ∀ X : Ξ × ℝ → ℝ, Motion R X z.val → ∀ t > 0,
        u (t,z) = (∫ p : Ξ × Ω, killed X (time M X) (datum hM g)
          (p.1,inverse (U p.2) t) ∂R.prod P) ∧
        u (t,z) = ∫ r, heat R X (time M X) (datum hM g) r
          ∂P.map (fun ω => inverse (U ω) t) := by
  obtain ⟨u,d,hq,hp,_,hu,he⟩ := a.classical_fractional (R:=R) H
  refine ⟨u,d,hq,hp,hu,?_⟩
  intro z X b t ht
  have hi := he z X b t ht
  have hf : Measurable (datum hM g) := g.continuous.measurable.comp continuous_projIcc.measurable
  exact ⟨hi,hi.trans (NonLocalLib.Core.RandomTime.mix_integral R P
    (killed_measurable b.measurable (time_meas b.measurable b.paths M) hf)
    (H.meas t) (killed_bound (fun _ => g.norm_coe_le_norm _)))⟩

-- claim: H4-t4-1@2
/-- One pair of functions solves both classical problems, uniquely in
each class. The two independent clocks agree at the stopped payoff. -/
theorem interval_both (H : Stable P U (1/2)) :
    ∃ y : C(Icc 0 M,ℝ), ∃ u d : ℝ × Icc 0 M → ℝ,
      (∀ x : Icc 0 M, x.val ∈ Ioo 0 M → y x = v x) ∧
      (y (projIcc 0 M hM.le 0) = 0 ∧ y (projIcc 0 M hM.le M) = 0) ∧
      Wave (1/2) u d ∧ FractionalProblem hM ν (1/2) g u d ∧
      FourthProblem hM ν g y u d ∧
      (∀ u' d', FractionalProblem hM ν (1/2) g u' d' →
        ∀ r > 0, ∀ w, u' (r,w) = u (r,w)) ∧
      (∀ u' d', FourthProblem hM ν g y u' d' →
        ∀ r > 0, ∀ w, u' (r,w) = u (r,w)) ∧
      ∀ z : Icc 0 M, ∀ X : Ξ × ℝ → ℝ, Motion R X z.val →
      ∀ Y : W × ℝ → ℝ, Motion Q Y 0 → ∀ t > 0,
        u (t,z) = (∫ p : Ξ × Ω, killed X (time M X) (datum hM g)
          (p.1,inverse (U p.2) t) ∂R.prod P) ∧
        u (t,z) = (∫ p : Ξ × W, killed X (time M X) (datum hM g)
          (p.1,|Y (p.2,t)|) ∂R.prod Q) := by
  obtain ⟨B,y,reg,hy,hb⟩ := a.prepare
  refine ⟨y,_,_,hy,hb,reg.input.wave H,fractional_exists reg H,fourth_exists reg H,
    fun _ _ h _ hr w => Spectrum.fractional_identification reg H h.1 h.2.1 h.2.2 hr w,
    fun _ _ h _ hr w => Spectrum.fourth_identification reg H h.1 h.2.1 h.2.2 hr w,?_⟩
  intro z X b Y q t ht
  have hi : reg.input.data.solution P U (t,z) = (∫ p : Ξ × Ω, killed X (time M X)
      (datum hM g) (p.1,inverse (U p.2) t) ∂R.prod P) :=
    payoff (hM:=hM) reg H (exit_interval hM b) ht
  have hm : Measurable (fun ω => Y (ω,t)) :=
    q.measurable.comp (measurable_id.prodMk measurable_const)
  have hf : Measurable (datum hM g) := g.continuous.measurable.comp continuous_projIcc.measurable
  exact ⟨hi,hi.trans (H.stopped_clocks b.measurable (time_meas b.measurable b.paths M)
    hf (fun x => g.norm_coe_le_norm _) ht hm (marginal_zero q ht))⟩

#print axioms interval_average
#print axioms interval_both

end Datum
end Sine
end Interval
end NonLocalLib.Application.H4.Fifth
