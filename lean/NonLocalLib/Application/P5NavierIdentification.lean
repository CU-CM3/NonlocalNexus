module

public import NonLocalLib.Application.P5NavierForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · Uniqueness and identification of all cluster points

A homogeneous solution difference is orthogonal to every fixed smooth vector test. The Dirichlet density hypothesis and the lower bound force the difference to vanish. Compactness works for each subsequence of the original path.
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

theorem Navier.unique [NeZero d] (h : Path Ω g r) (hd : DensityOn Ω)
    (hu : Navier b u) (hw : Navier b w) : u = w := by
  obtain ⟨y,L,hL,lim,hc⟩ := hd _ (regular_sub h.domain hu.1 hw.1)
  let C := uniformBound d Ω
  have hC : 0 ≤ C := by unfold C uniformBound; positivity
  have hzero (m : ℕ) := (hL m).vanish h.domain h.bounded hu hw y lim
  have small (ε : ℝ) (hε : 0 < ε) : ‖u-w‖^2 ≤ C*ε := by
    obtain ⟨N,hN⟩ := hc ε hε
    apply le_of_tendsto (lim.norm.pow 2)
    filter_upwards [eventually_ge_atTop N] with m hm
    have z := (((hzero m).const_mul 2).const_add ε).const_mul C
    rw [mul_zero,add_zero] at z
    apply ge_of_tendsto z
    filter_upwards [eventually_ge_atTop N] with n hn
    have hx := hN m hm n hn
    rw [(hL n).symm h (hL m)] at hx
    refine ((hL m).coercive h).1.trans (mul_le_mul_of_nonneg_left ?_ hC)
    linarith only [hx,((hL n).coercive h).2]
  have ht : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul C
  have hn : ‖u-w‖^2 ≤ 0 :=
    ge_of_tendsto ht (by filter_upwards [self_mem_nhdsWithin] with ε he; exact small ε he)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _))))

theorem Path.cluster [NeZero d] (h : Path Ω g r) (hm : Shape g)
    (hF : Signed d F) (hs : ∀ r, 1 < r → F r = 0)
    (b : H Ω) (z : ∀ i, Fiber Ω g (r i))
    (he : ∀ i, VolumeSolution Ω (inset Ω (r i)) (leading d g (r i)) (rescale d F (r i)) t b (z i))
    {L : ℝ} (hb : ∀ i, ‖J Ω _ _ (z i)‖^2 +
      energy (leading d g (r i)) (J Ω _ _ (z i)) ≤ L) :
    CompactAlong (fun i => J Ω _ _ (z i)) {u | Navier b u} := by
  let y (i : ℕ) := J Ω _ _ (z i)
  have H (i : ℕ) : Budget Ω g (r i) L (y i) := by
    have reg := h.reg i
    exact ⟨h.pos i,(stays (z i)).confined,
      energy_finite reg.kernel reg.nonneg (z i).val,
      (le_add_of_nonneg_left (sq_nonneg _)).trans (hb i)⟩
  have hM (i : ℕ) : ‖y i‖ ≤ Real.sqrt L :=
    Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (energy_nonneg (h.reg i).nonneg _)).trans (hb i))
  intro φ hφ
  obtain ⟨v,ψ,hψ,ht⟩ := shrinking_compact h.domain h.bounded h.density hm
    (h.limit.comp hφ) (y ∘ φ) (fun i => H (φ i)) (fun i => hM (φ i))
  refine ⟨ψ,v,hψ.tendsto_atTop,?_,ht⟩
  let κ := φ ∘ ψ
  have hl := h.limit.comp (hφ.comp hψ.tendsto_atTop)
  obtain ⟨r₀,h₀,hg⟩ := h.positive
  obtain ⟨s,h₁,h₂⟩ := exists_between (lt_min h₀ one_pos)
  refine ⟨P5.Directional.limit_regular h.domain h.bounded h.density hm
    ⟨h₁,(lt_min_iff.mp h₂).2⟩ (hg s ⟨h₁,(lt_min_iff.mp h₂).1⟩) hl
    (y ∘ κ) (fun i => H (κ i)) (fun i => hM (κ i)) ht,?_⟩
  intro p hv hk hi a
  exact identify h.domain h.bounded h.density h.positive hF hs
    (fun i => h.pos (κ i)) (fun i => h.unit (κ i)) hl b
    (fun i => z (κ i)) (fun i => he (κ i)) ht hv hk hi a

#print axioms Navier.unique
#print axioms Path.cluster

end NonLocalLib.Application.P5.LocalLimit
