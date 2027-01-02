module

public import NonLocalLib.Application.G1GaussianSignals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! A finite-dimensional minimax lower bound from two constant images. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1.Threshold
open ProbabilityTheory MeasureTheory Real Filter Topology Set
open scoped ENNReal NNReal Classical

variable {a u w x t m : ℝ} {D : ℝ → ℝ}

def total {n : ℕ} (δ : Fin n → ℝ → ℝ) (u : Fin n → ℝ) :=
  ∑ i, risk (δ i) (u i)

def oracle {n : ℕ} (u : Fin n → ℝ) := ∑ i, min (u i ^ 2) 1

def feasible (n : ℕ) (B : ℝ) : Prop :=
  ∃ δ : Fin n → ℝ → ℝ, (∀ i, Admissible (δ i)) ∧
    ∀ u : Fin n → ℝ, total δ u ≤ B*(1+oracle u)

def optimum (n : ℕ) : ℝ := sInf {B | feasible n B}

def bottom (m t : ℝ) := (1-1/t)^2 * (1-2/√t)^2 / (1+1/m+1/t)

variable {n : ℕ} {B : ℝ}

theorem feasible_nn (h : feasible n B) : 0 ≤ B := by
  obtain ⟨δ,_,h⟩ := h
  have h₀ := h (fun _ => 0)
  simp [oracle] at h₀
  exact (Finset.sum_nonneg (fun i _ => risk_nn (δ i) 0)).trans h₀

theorem lower_finite (ht : 4 ≤ t) (hm : exp (t^2/2) = (n:ℝ)) (h : feasible n B) :
    bottom n t * t^2 ≤ B := by
  have hp : 0 < t := by linarith
  have hn : 0 < (n:ℝ) := hm ▸ exp_pos _
  have hb := feasible_nn h
  obtain ⟨δ,hd,hδ⟩ := h
  let a := amplitude t
  have hzero : total δ (fun _ => 0) ≤ B := by simpa [oracle] using hδ (fun _ => 0)
  have ha : total δ (fun _ => a) ≤ B*(1+(n:ℝ)) := by
    apply (hδ _).trans
    apply mul_le_mul_of_nonneg_left _ hb
    apply add_le_add le_rfl
    have he : (∑ _ : Fin n, (1:ℝ)) = (n:ℝ) := by simp
    rw [← he]
    exact Finset.sum_le_sum fun i _ => min_le_right _ _
  have h₁ : (n:ℝ)*((1-1/t)^2*a^2) ≤
      total δ (fun _ => a) + ((n:ℝ)/t)*total δ (fun _ => 0) := by
    have H := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      two_signal ht (show a = amplitude t from rfl) (hd i)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Finset.sum_add_distrib,← Finset.mul_sum,hm] at H
    exact H
  have h₂ := h₁.trans (add_le_add ha (mul_le_mul_of_nonneg_left hzero (by positivity)))
  have h₃ : 0 < 1+1/(n:ℝ)+1/t := by positivity
  have hs := Real.sqrt_pos.mpr hp
  have h₄ : (1-2/√t)*t = a := by
    unfold a amplitude
    field_simp
    nlinarith [Real.sq_sqrt hp.le]
  rw [bottom,div_mul_eq_mul_div,div_le_iff₀ h₃,mul_assoc,← mul_pow,h₄]
  apply le_of_mul_le_mul_left _ hn
  exact h₂.trans_eq (by field_simp; ring)

#print axioms lower_finite

end NonLocalLib.Application.G1.Threshold
