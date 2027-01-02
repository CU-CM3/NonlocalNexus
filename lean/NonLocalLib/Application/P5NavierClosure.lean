module

public import NonLocalLib.Application.P5NavierTest
public import NonLocalLib.Core.SourceTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · Interior vector tests and Dirichlet density

Use finite sums of smooth compact component tests with their actual local action. The density input is independent of the forcing, the kernels and the nonlocal solutions.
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

inductive Smooth (Ω : Set (V d)) : H Ω → (H Ω → ℝ) → Prop where
  | basic {v : V d → ℝ} {a : V d} {w : H Ω}
      (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (hi : tsupport v ⊆ Ω)
      (hw : (w : V d → V d) =ᵐ[fieldMeasure Ω] fun x => v x • a) :
      Smooth Ω w (fun u => distribution u v a)
  | add {w y : H Ω} {l k : H Ω → ℝ} (h : Smooth Ω w l) (j : Smooth Ω y k) :
      Smooth Ω (w+y) (l+k)

/-- Approximation in the Dirichlet energy of the local Navier operator.
The four terms give the energy of the difference of two smooth tests. -/
def DensityOn (Ω : Set (V d)) : Prop :=
  ∀ u : H Ω, P5.Directional.Regular u →
    ∃ (y : ℕ → H Ω) (L : ℕ → H Ω → ℝ), (∀ i, Smooth Ω (y i) (L i)) ∧
      Tendsto y atTop (𝓝 u) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
        L i (y i) - L j (y i) - L i (y j) + L j (y j) ≤ ε

theorem regular_sub (hΩ : IsOpen Ω) (hu : P5.Directional.Regular u) (hw : P5.Directional.Regular w) :
    P5.Directional.Regular (u-w) := by
  intro e he
  obtain ⟨i,hi,hi'⟩ := hu e he
  obtain ⟨j,hj,hj'⟩ := hw e he
  refine ⟨i-j,?_,SourceForm.first_sub hi' hj'⟩
  have ha : ∀ᵐ x ∂volume, x ∈ Ω → (u-w : H Ω) x = u x - w x := by
    rw [← ae_restrict_iff' hΩ.measurableSet]
    exact Lp.coeFn_sub _ _
  filter_upwards [hi,hj,Lp.coeFn_sub i j,ha] with x hx hy he' hx'
  rw [he',Pi.sub_apply,hx,hy]
  by_cases h : x ∈ Ω
  · simp only [zeroField,indicator_of_mem h,hx' h,inner_sub_left]
  simp [zeroField,h]

theorem Smooth.vanish (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hw : Smooth Ω w l) {x y : H Ω} (hx : Navier b x) (hy : Navier b y)
    (z : ℕ → H Ω) (hz : Tendsto z atTop (𝓝 (x-y))) :
    Tendsto (fun n => l (z n)) atTop (𝓝 0) := by
  have : IsFiniteMeasure (fieldMeasure Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  induction hw with
  | @basic v a w hv hk hi _ =>
    obtain ⟨M,bv⟩ := bounds hv hk
    have h : distribution (x-y) v a = 0 := by
      have e : distribution (x-y) v a = distribution x v a - distribution y v a := by
        unfold distribution
        rw [← integral_sub (local_int hΩ hb bv a _) (local_int hΩ hb bv a _)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub x y] with u hu
        rw [hu,Pi.sub_apply,local_sub]
      rw [e,hx.2 v hv hk hi a,hy.2 v hv hk hi a,sub_self]
    rw [← h]
    exact distribution_limit hΩ hb bv a z hz
  | add _ _ ih ik =>
    simpa only [Pi.add_apply,add_zero] using ih.add ik

structure Path (Ω : Set (V d)) (g : ℝ → ℝ) (r : ℕ → ℝ) : Prop where
  domain : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  density : Density d g
  positive : ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, 0 < g r
  pos : ∀ i, 0 < r i
  unit : ∀ i, r i ≤ 1
  limit : Tendsto r atTop (𝓝 0)

abbrev Fiber (Ω : Set (V d)) (g : ℝ → ℝ) (h : ℝ) :=
  State Ω (inset Ω h) (leading d g h)

def Admissible (Ω : Set (V d)) (g : ℝ → ℝ) (r : ℕ → ℝ) (u : H Ω) :=
  ∀ᶠ n in atTop, ∃ z : Fiber Ω g (r n), J Ω _ _ z = u

theorem Path.reg [NeZero d] (h : Path Ω g r) (n : ℕ) :
    Region Ω (inset Ω (r n)) (leading d g (r n)) :=
  region_horizon h.domain h.bounded h.density h.positive (h.pos n) (h.unit n)

theorem Smooth.admit [NeZero d] (h : Path Ω g r) (hw : Smooth Ω w l) :
    Admissible Ω g r w := by
  induction hw with
  | @basic v a w hv hk hi hw =>
    obtain ⟨D,hD,ht⟩ := interior_test h.domain h.bounded hk hi
    filter_upwards [h.limit.eventually (gt_mem_nhds hD)] with n hn
    obtain ⟨z,hz⟩ := test_lift (h.reg n) hv hk (ht (r n) (h.pos n) hn).2 a
    exact ⟨z,Lp.ext (hz.trans hw.symm)⟩
  | add _ _ ih ik =>
    filter_upwards [ih,ik] with n hi hk
    obtain ⟨z,rfl⟩ := hi
    obtain ⟨y,rfl⟩ := hk
    exact ⟨z+y,map_add _ _ _⟩

#print axioms Smooth.admit

end NonLocalLib.Application.P5.LocalLimit
