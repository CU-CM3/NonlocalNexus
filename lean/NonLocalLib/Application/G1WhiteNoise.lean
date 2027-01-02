module

public import NonLocalLib.Application.G1MinimaxLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A finite test for the noise assumptions of G1 Theorem 3.6.
The noise has four independent coordinates with the same three-point law.
The lower bound holds after any change of coordinates preserving squared norm. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1.WhiteNoise
open Real Finset
open NonLocalLib.Application.G1.Threshold

abbrev Index := Fin 4
abbrev Atom := Fin 3
abbrev Outcome := Index → Atom

def val (x : Atom) : ℝ := if x = 0 then 0 else if x = 1 then 256 else -256

def prob (x : Atom) : ℝ := if x = 0 then 65535/65536 else 1/131072

def mass (ω : Outcome) := ∏ i, prob (ω i)

def energy (x : Index → ℝ) := ∑ i, x i ^ 2

def draw (ω : Outcome) (i : Index) := val (ω i)

theorem distribution :
    (∀ x, 0 ≤ prob x) ∧ ∑ x, prob x = 1 ∧ ∑ x, prob x * val x = 0 ∧
    ∑ x, prob x * val x ^ 2 = 1 := by
  refine ⟨fun x => ?_,?_,?_,?_⟩
  · unfold prob; split <;> norm_num
  all_goals norm_num [Fin.sum_univ_succ,prob,val]

theorem product_total : ∑ ω, mass ω = 1 := by
  rw [show mass = fun ω => ∏ i, prob (ω i) from rfl,← Fintype.prod_sum (fun (_ : Index) (j : Atom) => prob j)]
  simp [distribution.2.1]

theorem expected_one (i : Index) : ∑ ω, mass ω * val (ω i)^2 = 1 := by
  let f (k : Index) (a : Atom) := prob a * (if k=i then val a ^ 2 else 1)
  have hf (k : Index) : ∑ a, f k a = 1 := by
    by_cases h : k=i
    · simpa only [f,h,ite_true] using distribution.2.2.2
    simpa only [f,h,ite_false,mul_one] using distribution.2.1
  have h := Fintype.prod_sum f
  simp only [hf,prod_const_one] at h
  rw [h]
  apply sum_congr rfl
  intro ω _
  simp only [f,prod_mul_distrib,mass]
  simp

theorem expected_energy : ∑ ω, mass ω * energy (draw ω) = 4 := by
  simp only [energy,draw,mul_sum]
  rw [sum_comm]
  simp [expected_one,Index]

theorem large_or_zero (ω : Outcome) : energy (draw ω) = 0 ∨ 65536 ≤ energy (draw ω) := by
  by_cases h : ∀ i, ω i = 0
  · left; simp [energy,draw,val,h]
  push Not at h
  obtain ⟨i,hi⟩ := h
  right
  apply le_trans _ (single_le_sum (f:=fun j => draw ω j ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i))
  unfold draw val
  rw [ite_eq_right hi]
  split <;> norm_num

theorem level : universal 4 ≤ 2 ∧ 2 * log 4 + 1 < 31/8 := by
  have h := (abs_le.mp Real.log_two_near_10).2
  have he : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  constructor
  · unfold universal
    rw [Nat.cast_ofNat,Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith⟩
  linarith

theorem retained (soft : Bool) (x : Index → ℝ)
    (h : energy x = 0 ∨ 65536 ≤ energy x) :
    31/32 * energy x ≤ energy (fun i => cutoff soft (universal 4) (x i)) := by
  rcases h with h|h
  · rw [h,mul_zero]
    exact sum_nonneg fun i _ => sq_nonneg _
  have hh (z : ℝ) : 63/64*z^2 - 256 ≤ (cutoff soft (universal 4) z)^2 := by
    let v := cutoff soft (universal 4) z
    have he := pow_le_pow_left₀ (abs_nonneg (v-z))
      ((cutoff_gap soft (Real.sqrt_nonneg _) z).trans level.1) 2
    rw [sq_abs] at he
    change _ ≤ v^2
    nlinarith [sq_nonneg (z-64*(z-v)),sq_nonneg (z-v)]
  have b := sum_le_sum (s:=univ) fun i _ => hh (x i)
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  unfold energy at *
  norm_num at b
  linarith

/-- At the zero signal the oracle risk vanishes. The proposed bound with
variance one fails for both thresholds, even for an arbitrary orthogonal basis. -/
theorem failure (soft : Bool) (B : (Index → ℝ) → Index → ℝ)
    (hB : ∀ u, energy (B u) = energy u) :
    2 * log 4 + 1 < ∑ ω, mass ω *
      energy (fun i => cutoff soft (universal 4) (B (draw ω) i)) := by
  apply level.2.trans_le
  have e : (31:ℝ)/8 = ∑ ω, mass ω * (31/32 * energy (draw ω)) := by
    rw [show (31:ℝ)/8 = 31/32*4 by norm_num,← expected_energy,mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [e]
  apply sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => distribution.1 _)
  have h := retained soft (B (draw ω)) (by rw [hB]; exact large_or_zero ω)
  rwa [hB] at h

#print axioms distribution
#print axioms product_total
#print axioms failure

end NonLocalLib.Application.G1.WhiteNoise
