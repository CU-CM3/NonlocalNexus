module

public import NonLocalLib.Application.I5OptimalGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I5 · a moving-test estimate for the coupled equations

Taking the error pair as tests cancels the two observation terms.
This argument bounds both the local-limit defect and a conforming approximation
with its own lift, using the Poincaré constant only on homogeneous differences.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I5

open Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The form (3.12a) in graph coordinates. -/
def block (β : ℝ) (u w v z : F × H) : ℝ :=
  β * ⟪u.1, v.1⟫ + ⟪w.2, v.2⟫ + ⟪w.1, z.1⟫ - ⟪u.2, z.2⟫

/-- Energy and observation discrepancy. -/
def size (u : F × H) : ℝ := ‖u.1‖ + ‖u.2‖

/-- Stability factor in the sum of the two graph norms. -/
def gain (β C : ℝ) : ℝ := (1 + C) * (2 / min β 1)

theorem block_sub (β : ℝ) (u w p q v z : F × H) :
    block β (u - p) (w - q) v z = block β u w v z - block β p q v z := by
  simp only [block, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
  ring

theorem System.test {V : Submodule ℝ (F × H)} {g : F × H} {t : H} {β : ℝ}
    {u w : F × H} {f : H} (s : System V g t β u w f) (v z : F × H)
    (hv : v ∈ V) (hz : z ∈ V) : block β u w v z = -⟪t, z.2⟫ := by
  have hf : ⟪β • f + w.2, v.2⟫ = 0 := by rw [s.2.2.1, inner_zero_left]
  rw [inner_add_left, real_inner_smul_left] at hf
  rw [block, s.1.2 _ hv, s.2.2.2 _ hz, inner_sub_left, hf]
  ring

theorem control_error {β : ℝ} (hβ : 0 < β) {f k a b : H}
    (h : β • f + a = 0) (j : β • k + b = 0) :
    ‖f - k‖ = ‖a - b‖ / β := by
  have he : a - b = -(β • (f - k)) := by
    rw [eq_neg_of_add_eq_zero_right h, eq_neg_of_add_eq_zero_right j, smul_sub]
    abel
  rw [he, norm_neg, norm_smul, Real.norm_of_nonneg hβ.le, mul_div_cancel_left₀ _ hβ.ne']

omit [InnerProductSpace ℝ F] [InnerProductSpace ℝ H] in
theorem size_nonneg (a : F × H) : 0 ≤ size a := add_nonneg (norm_nonneg _) (norm_nonneg _)

omit [InnerProductSpace ℝ F] [InnerProductSpace ℝ H] in
theorem pair_size_add (a b : F × H) : size (a + b) ≤ size a + size b := by
  simp only [size, Prod.fst_add, Prod.snd_add]
  linarith [norm_add_le a.1 b.1, norm_add_le a.2 b.2]

theorem energy_bound {β r a b : ℝ} (hβ : 0 < β)
    (h : β * a ^ 2 + b ^ 2 ≤ r * (a + b)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    a + b ≤ 2 / min β 1 * r := by
  let m := min β 1
  have hm : 0 < m := lt_min hβ one_pos
  have hl : m * (a + b) ^ 2 ≤ 2 * r * (a + b) := by
    nlinarith [mul_le_mul_of_nonneg_right (show m ≤ β from min_le_left _ _) (sq_nonneg a),
      mul_le_mul_of_nonneg_right (show m ≤ 1 from min_le_right _ _) (sq_nonneg b),
      mul_nonneg hm.le (sq_nonneg (a - b))]
  rcases (add_nonneg ha hb).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg (div_nonneg (by norm_num) hm.le) hr
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  apply le_of_mul_le_mul_right _ hp
  nlinarith

/-- Uniform residual control on the actual test space. -/
theorem defect_bound (V : Submodule ℝ (F × H)) {β C r : ℝ}
    (hβ : 0 < β) (hc : 0 ≤ C) (hr : 0 ≤ r)
    (obs : ∀ v ∈ V, ‖v.2‖ ≤ C * ‖v.1‖)
    {g u w p q : F × H} {t f : H} (sol : System V g t β u w f)
    (hp : p - g ∈ V) (hq : q ∈ V)
    (defect : ∀ v ∈ V, ∀ z ∈ V,
      -⟪t, z.2⟫ - block β p q v z ≤ r * (‖v.1‖ + ‖z.1‖)) :
    size (u - p) + size (w - q) ≤ gain β C * r := by
  have ha : u - p ∈ V := by simpa using V.sub_mem sol.1.1 hp
  have hb := V.sub_mem sol.2.1 hq
  have h := defect _ ha _ hb
  rw [← sol.test _ _ ha hb, ← block_sub, block, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm (w - q).2 (u - p).2] at h
  have l := energy_bound hβ (a := ‖(u - p).1‖) (b := ‖(w - q).1‖)
    (by linarith) (norm_nonneg _) (norm_nonneg _) hr
  unfold size gain
  linarith [obs _ ha, obs _ hb, mul_le_mul_of_nonneg_left l hc]

end NonLocalLib.Application.I5
