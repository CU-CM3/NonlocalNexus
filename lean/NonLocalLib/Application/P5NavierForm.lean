module

public import NonLocalLib.Application.P5NavierClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · Symmetry and coercivity of the limiting form

Use the fixed-test error with zero signed coupling. Every finite vector test is eventually admissible. Both the symmetry and the uniform lower bound pass to the local pairings.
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
variable {b : H Ω} {l l' : H Ω → ℝ} {r : ℕ → ℝ}

theorem Smooth.pair_limit [NeZero d] (h : Path Ω g r) (hw : Smooth Ω w l)
    (hu : Admissible Ω g r u) :
    Tendsto (fun i => paired (leading d g (r i)) u w) atTop (𝓝 (l u)) := by
  have : IsFiniteMeasure (fieldMeasure Ω) := isFiniteMeasure_restrict.mpr h.bounded.measure_lt_top.ne
  induction hw with
  | @basic v a w hv hk hi hw =>
    obtain ⟨M,bv⟩ := bounds hv hk
    obtain ⟨D,hD,hd⟩ := interior_test h.domain h.bounded hk hi
    let K : ℝ → ℝ := fun _ => 0
    have hf : Signed d K := ⟨measurable_const,integrable_zero _ _ _⟩
    have hs : ∀ x, 1 < x → K x = 0 := fun _ _ => rfl
    rw [← tendsto_sub_nhds_zero_iff]
    apply squeeze_zero_norm' (a:=fun n => cost M (total d K) a 0 (r n) *
      ((1 + (fieldMeasure Ω).real univ) * ‖u‖))
    · filter_upwards [hu,h.limit.eventually (gt_mem_nhds hD)] with n hn hr
      obtain ⟨z,rfl⟩ := hn
      obtain ⟨hwin,hsub⟩ := hd (r n) (h.pos n) hr
      obtain ⟨y,hy⟩ := test_lift (h.reg n) hv hk hsub a
      have he := probe_pairing h.domain h.bounded h.density hf hs (h.pos n)
        (h.unit n) hv hwin a 0 z y hy hk
      have hy' : J Ω _ _ y = w := Lp.ext (hy.trans hw.symm)
      rw [hy',zero_mul,add_zero] at he
      rw [Real.norm_eq_abs,← he]
      exact test_gap h.domain h.bounded h.density hf hs bv (h.pos n) (h.unit n) 0 a _
    have hc : Continuous (cost M (total d K) a 0) := by unfold cost; fun_prop
    simpa [Function.comp_def,cost] using (((hc.tendsto 0).comp h.limit).mul_const
      ((1 + (fieldMeasure Ω).real univ) * ‖u‖))
  | @add w y l k h₁ h₂ ih ik =>
    apply (ih.add ik).congr'
    filter_upwards [hu,h₁.admit h,h₂.admit h] with n hu' hw hy
    obtain ⟨z,rfl⟩ := hu'
    obtain ⟨p,rfl⟩ := hw
    obtain ⟨q,rfl⟩ := hy
    have hg := h.reg n
    rw [← map_add,← hg.pairing,← hg.pairing,← hg.pairing,map_add,inner_add_right]

theorem Smooth.symm [NeZero d] (h : Path Ω g r)
    (hu : Smooth Ω u l) (hw : Smooth Ω w l') : l w = l' u := by
  apply tendsto_nhds_unique (hu.pair_limit h (hw.admit h))
  apply (hw.pair_limit h (hu.admit h)).congr'
  filter_upwards [hu.admit h,hw.admit h] with n hu' hw'
  obtain ⟨p,rfl⟩ := hu'
  obtain ⟨q,rfl⟩ := hw'
  rw [← (h.reg n).pairing,← (h.reg n).pairing,real_inner_comm]

theorem Smooth.coercive [NeZero d] (h : Path Ω g r) (hu : Smooth Ω u l) :
    ‖u‖^2 ≤ uniformBound d Ω * l u ∧ 0 ≤ l u := by
  have ht := hu.pair_limit h (hu.admit h)
  have he : ∀ᶠ n in atTop, ‖u‖^2 ≤ uniformBound d Ω * paired (leading d g (r n)) u u ∧
      0 ≤ paired (leading d g (r n)) u u := by
    filter_upwards [hu.admit h] with n hn
    obtain ⟨z,rfl⟩ := hn
    rw [← (h.reg n).pairing,real_inner_self_eq_norm_sq]
    refine ⟨?_,sq_nonneg _⟩
    rw [(h.reg n).sq]
    exact uniform_poincare h.domain h.bounded h.density (h.pos n) (h.unit n) z
  exact ⟨ge_of_tendsto (ht.const_mul _) (he.mono fun _ hh => hh.1),
    ge_of_tendsto ht (he.mono fun _ hh => hh.2)⟩

#print axioms Smooth.coercive

end NonLocalLib.Application.P5.LocalLimit
