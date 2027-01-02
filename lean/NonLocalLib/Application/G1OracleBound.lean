module

public import NonLocalLib.Application.G1ScalarCap
public import NonLocalLib.Application.G1MinimaxLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Finite Gaussian oracle comparisons at the original universal threshold. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1.Threshold
open ProbabilityTheory MeasureTheory Real Filter Topology Set
open scoped ENNReal NNReal Classical

variable {a u w x t m : ℝ} {D : ℝ → ℝ}

def factor (t : ℝ) := t^2+1

theorem uniform_envelope (soft : Bool) (ht : 0 ≤ t) (u : ℝ) :
    risk (cutoff soft t) u ≤ factor t / exp (t^2/2) + factor t * min (u^2) 1 := by
  rcases le_total 1 (u^2) with h|h
  · rw [min_eq_right h,mul_one,add_comm]
    exact signal_cap soft ht u
  rw [min_eq_left h]
  exact signal_allowance soft ht u

variable {n : ℕ}

-- claim: G1-t3-6@2
/-- The printed finite factor for t at least four and the uniform
fallback (t+1) squared for the remaining sample sizes. -/
theorem oracle_bound (soft : Bool) (ht : 0 ≤ t) (hm : exp (t^2/2) = (n:ℝ))
    (u : Fin n → ℝ) :
    total (fun _ => cutoff soft t) u ≤ factor t * (1+oracle u) := by
  have hn : 0 < (n:ℝ) := hm ▸ exp_pos _
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i => fun _ => uniform_envelope soft ht (u i)).trans_eq
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,hm,mul_div_cancel₀ _ hn.ne',oracle]
  ring

theorem squeeze_risk (ht : 4 ≤ t) (hm : exp (t^2/2) = (n:ℝ)) :
    bottom n t ≤ optimum n / t^2 ∧ optimum n / t^2 ≤ 1+(1/t)^2 := by
  have hp : 0 < t := by linarith
  have hw : feasible n (factor t) :=
    ⟨fun _ => cutoff false t,fun _ => (broad_risk false hp.le).1,oracle_bound false hp.le hm⟩
  have hb : BddBelow {B | feasible n B} := ⟨0,fun _ h => feasible_nn h⟩
  have hi : optimum n ≤ factor t := csInf_le hb hw
  constructor
  · rw [le_div_iff₀ (by positivity)]
    exact le_csInf ⟨_,hw⟩ (fun _ h => lower_finite ht hm h)
  rw [div_le_iff₀ (by positivity)]
  rw [factor] at hi
  exact hi.trans_eq (by field_simp)

#print axioms oracle_bound
#print axioms squeeze_risk

end NonLocalLib.Application.G1.Threshold
