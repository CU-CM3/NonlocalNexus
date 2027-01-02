module

public import NonLocalLib.Application.S01IncreasingForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S01 · recovering the original weak equation from bounded cutoffs

A finite-energy test has bounded energies along all cutoffs. The
Euler equation follows from a scalar quadratic estimate. This argument
does not require convergence of the strong operators at moving tests.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S01

open Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : Family H} {c : ℝ} {f : StrongDual ℝ H}

def Finite (B : Family H) (x : H) : Prop := ∃ R : ℝ, ∀ n, B n x x ≤ R

def LimitEquation (B : Family H) (f : StrongDual ℝ H) (u : H) : Prop :=
  Finite B u ∧ ∀ v, Finite B v → Tendsto (fun n => B n u v) atTop (𝓝 (f v))

theorem Increasing.cs (h : Increasing B c) (n : ℕ) (x y : H) :
    B n x y ^ 2 ≤ B n x x * B n y y := by
  by_cases hy : y = 0
  · simp [hy]
  have pos := (mul_pos h.pos (pow_pos (norm_pos_iff.mpr hy) 2)).trans_le (h.lower n y)
  have j := h.nonneg n ((B n y y) • x - (B n x y) • y)
  rw [h.expand] at j
  simp only [map_smul, smul_eq_mul] at j
  change 0 ≤ B n y y * (B n y y * B n x x) - 2 * (B n x y * (B n y y * B n x y)) +
    B n x y * (B n x y * B n y y) at j
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [j]

theorem Increasing.unique (h : Increasing B c) {u v : H}
    (hu : LimitEquation B f u) (hv : LimitEquation B f v) : u = v := by
  have e := ((hu.2 u hu.1).sub (hv.2 u hu.1)).sub ((hu.2 v hv.1).sub (hv.2 v hv.1))
  simp only [sub_self] at e
  have le : c * ‖u - v‖ ^ 2 ≤ 0 := by
    apply ge_of_tendsto e
    exact Eventually.of_forall fun n => by
      have b := h.lower n (u - v)
      simp only [map_sub] at b
      exact b
  by_contra hne
  exact (not_lt.mpr le) (mul_pos h.pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2))

theorem Increasing.limit [CompleteSpace H] (h : Increasing B c) (f : StrongDual ℝ H) :
    ∃ (u : H) (z : ℕ → H), LimitEquation B f u ∧
      (∀ n v, B n (z n) v = f v) ∧ Tendsto z atTop (𝓝 u) ∧
      Tendsto (fun n => B n (u - z n) (u - z n)) atTop (𝓝 0) := by
  obtain ⟨z, M, eq, lim, top, est⟩ := h.minima f
  have gap : Tendsto (fun n => M - objective B f n (z n)) atTop (𝓝 0) := by
    simpa using lim.const_sub M
  have cz : CauchySeq z := by
    rw [Metric.cauchySeq_iff']
    intro ε he
    obtain ⟨N, e⟩ := eventually_atTop.1
      (gap.eventually (gt_mem_nhds (mul_pos h.pos (pow_pos he 2))))
    refine ⟨N, fun n hn => ?_⟩
    have l := ((h.lower N _).trans (est N n hn)).trans_lt (e N le_rfl)
    rw [dist_eq_norm]
    exact lt_of_not_ge fun hne => (not_le.mpr l)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hne _) h.pos.le)
  obtain ⟨u, zu⟩ := cauchySeq_tendsto_of_complete cz
  have b (n : ℕ) : B n (u - z n) (u - z n) ≤ M - objective B f n (z n) := by
    have cont : Continuous (fun v => B n (v - z n) (v - z n)) := by fun_prop
    exact le_of_tendsto (cont.continuousAt.tendsto.comp zu)
      (eventually_atTop.2 ⟨n, est n⟩)
  have small : Tendsto (fun n => B n (u - z n) (u - z n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => h.nonneg _ _) b gap
  refine ⟨u, z, ⟨?_, ?_⟩, eq, zu, small⟩
  · refine ⟨M + 2 * f u, fun n => ?_⟩
    have e := h.gap (u := z n) (v := u) (eq n _)
    unfold objective at e
    have t := b n
    unfold objective at t
    linarith
  · rintro v ⟨R, hv⟩
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun n => show ‖B n u v - f v‖ ≤ Real.sqrt (B n (u - z n) (u - z n) * R) by
        have e := (h.cs n (u - z n) v).trans
          (mul_le_mul_of_nonneg_left (hv n) (h.nonneg _ _))
        have he : B n (u - z n) v = B n u v - f v := by
          rw [map_sub, ← eq n v]
          rfl
        rw [he] at e
        rw [Real.norm_eq_abs]
        exact Real.le_sqrt_of_sq_le (by rwa [sq_abs]))
    simpa using (small.mul_const R).sqrt

end NonLocalLib.Application.S01
