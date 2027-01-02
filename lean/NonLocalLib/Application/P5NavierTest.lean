module

public import NonLocalLib.Application.P5TestGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · The distributional equation at each strong limit

Compactly supported component tests determine the weak Navier equation. Pass to the limit against the exact volume-constrained equilibria after the support margin becomes admissible.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5.LocalLimit

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open JumpSpace Probe BondHistory RadialMoment Horizon Isotropic NonLocalLib.Core.Directional
open scoped ContDiff
variable {d : ℕ} {Ω U : Set (V d)} {ρ g F : ℝ → ℝ} {δ D M t : ℝ}
    {f : V d → V d} {v : V d → ℝ} {a : V d} {u w : H Ω}

def distribution (u : H Ω) (v : V d → ℝ) (a : V d) :=
  ∫ x, localAction v a x (u x) ∂fieldMeasure Ω

def Navier (b u : H Ω) :=
  P5.Directional.Regular u ∧
  ∀ v : V d → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
    ∀ a : V d, distribution u v a = rhs b v a

theorem distribution_limit (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (b : Bounds v M)
    (a : V d) (y : ℕ → H Ω) (hy : Tendsto y atTop (𝓝 u)) :
    Tendsto (fun n => distribution (y n) v a) atTop (𝓝 (distribution u v a)) := by
  have : IsFiniteMeasure (fieldMeasure Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨C,hC,hc⟩ := local_bound hb b a
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm (a:=fun n => C * ((1 + (fieldMeasure Ω).real univ) * ‖y n-u‖))
  · intro n
    rw [distribution,distribution,← integral_sub (local_int hΩ hb b a _) (local_int hΩ hb b a _)]
    have hi := ((Lp.memLp (y n-u)).integrable (by norm_num)).norm.const_mul C
    refine (norm_integral_le_of_norm_le hi ?_).trans ?_
    · filter_upwards [ae_restrict_mem hΩ.measurableSet,Lp.coeFn_sub (y n) u] with x hx he
      rw [Real.norm_eq_abs,local_sub,he,Pi.sub_apply]
      exact hc _ hx _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (displacement_l1 _) hC
  simpa using ((hy.sub_const u).norm.const_mul (1+(fieldMeasure Ω).real univ)).const_mul C

theorem identify [NeZero d] (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : Density d g) (hpos : ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, 0 < g r)
    (hF : Signed d F) (hs : ∀ r, 1 < r → F r = 0)
    {r : ℕ → ℝ} (hp : ∀ n, 0 < r n) (hl : ∀ n, r n ≤ 1)
    (hr : Tendsto r atTop (𝓝 0)) (b : H Ω)
    (z : ∀ n, State Ω (inset Ω (r n)) (leading d g (r n)))
    (he : ∀ n, VolumeSolution Ω (inset Ω (r n)) (leading d g (r n)) (rescale d F (r n)) t b (z n))
    (hy : Tendsto (fun n => J Ω _ _ (z n)) atTop (𝓝 u))
    (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (hi : tsupport v ⊆ Ω)
    (a : V d) : distribution u v a = rhs b v a := by
  have : IsFiniteMeasure (fieldMeasure Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨D,hD,hmargin⟩ := interior_test hΩ hb hk hi
  obtain ⟨N,bv⟩ := bounds hv hk
  let y (n : ℕ) := J Ω _ _ (z n)
  have ht : Tendsto (fun n => rhs b v a - distribution (y n) v a) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun n => cost N (total d F) a t (r n) *
      ((1 + (fieldMeasure Ω).real univ) * ‖y n‖))
    · filter_upwards [hr.eventually (gt_mem_nhds hD)] with n hn
      obtain ⟨hw,hs'⟩ := hmargin (r n) (hp n) hn
      rw [Real.norm_eq_abs,← weak_test hΩ hb hg hpos hF hs (hp n) (hl n) hv hk hw hs' a b (z n) (he n)]
      exact test_gap hΩ hb hg hF hs bv (hp n) (hl n) t a (y n)
    have hc : Continuous (cost N (total d F) a t) := by unfold cost; fun_prop
    have hc' := ((hc.tendsto 0).comp hr).mul (hy.norm.const_mul (1 + (fieldMeasure Ω).real univ))
    simpa only [Function.comp_apply,y,cost,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] using hc'
  exact (sub_eq_zero.mp (tendsto_nhds_unique
    ((distribution_limit hΩ hb bv a y hy).const_sub (rhs b v a)) ht)).symm

#print axioms identify

end NonLocalLib.Application.P5.LocalLimit
