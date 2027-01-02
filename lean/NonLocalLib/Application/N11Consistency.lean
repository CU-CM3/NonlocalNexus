module

public import NonLocalLib.Application.N11PanelClasses
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Consistency of the assembled form from the moment rules, without assuming local errors. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.FractionalRule
open Finset Real
open N11.Elements

variable {X : Type*} [MeasurableSpace X] {ι τ ε J : Type*}
    [Fintype τ] [Fintype ε] [Fintype J] [DecidableEq ι]

def form (S : τ → Finset ι) (W : τ × τ × ι × ι → Entry X J)
    (F : τ × ε × ι × ι → Entry X J) (eval : Entry X J → ℝ) (u v : ι → ℝ) :=
  (∑ k, ∑ l, block (S k ∪ S l) (fun i j => eval (W (k,l,i,j))) u v) +
    ∑ k, ∑ e, block (S k) (fun i j => eval (F (k,e,i,j))) u v

omit [DecidableEq ι] in
theorem block_sub (S : Finset ι) (w b : ι → ι → ℝ) (u v : ι → ℝ) :
    block S (fun i j => w i j - b i j) u v = block S w u v - block S b u v := by
  simp only [block,sub_mul,sum_sub_distrib]

omit [Fintype J] in
theorem form_sub (S : τ → Finset ι) (W : τ × τ × ι × ι → Entry X J)
    (F : τ × ε × ι × ι → Entry X J) (a b : Entry X J → ℝ) (u v : ι → ℝ) :
    form S W F a u v - form S W F b u v =
      form S W F (fun p => a p - b p) u v := by
  unfold form
  have h (t : Finset ι) (M : ι → ι → Entry X J) :
      block t (fun i j => a (M i j) - b (M i j)) u v =
        block t (fun i j => a (M i j)) u v - block t (fun i j => b (M i j)) u v :=
    block_sub t _ _ u v
  have h₁ (k l : τ) := h (S k ∪ S l) fun i j => W (k,l,i,j)
  have h₂ (k : τ) (e : ε) := h (S k) fun i j => F (k,e,i,j)
  simp only [h₁,h₂,sum_sub_distrib]
  ring

variable [Fintype ι]

def bulkDenom (A : τ → ℝ) (p : τ × τ × ι × ι) := min (A p.1) (A p.2.1)

def edgeDenom (A : τ → ℝ) (p : τ × ε × ι × ι) := A p.1

-- claim: N11-t10@2
/-- Four maxima, two physical measure budgets and the P1 mass norm.
Every local error used here follows from the fractional moment rules.
The square root trace count uses a lower edge length separately from
the lower area bound for the volume count. -/
theorem consistency (s : ℝ) (S : τ → Finset ι) (A : τ → ℝ) (ℓ : ε → ℝ)
    (W : τ × τ × ι × ι → Entry X J) (F : τ × ε × ι × ι → Entry X J)
    (touch : τ → τ → Bool) (boundary : τ → ε → Bool)
    (u v : ι → ℝ) (n : ℕ) {c b M P : ℝ} (hc : 0 < c) (hb : 0 < b)
    (ha : ∀ k, 0 < A k) (hs : ∀ k, (S k).card ≤ 3)
    (hA : ∀ k, c ≤ A k * (n:ℝ)) (hℓ : ∀ e, b ≤ ℓ e * √(n:ℝ))
    (hM : ∑ k, A k ≤ M) (hP : ∑ e, ℓ e ≤ P) :
    let B := classBound s W (bulkDenom A) (fun p => touch p.1 p.2.1)
    let D := classBound s F (edgeDenom A) (fun p => boundary p.1 p.2.1)
    |form S W F (fun E => E.exactValue s) u v - form S W F (fun E => E.ruleValue s) u v| ≤
      (144 * (M*(n:ℝ)/c) * (B true+B false) + 36 * (P*√(n:ℝ)/b) * (D true+D false)) *
        (normP1 S A u * normP1 S A v) := by
  intro B D
  have hn := count_from_measure A hc (by positivity) hA hM
  have he := count_from_measure ℓ hb (by positivity) hℓ hP
  have hb' : 0 ≤ B true + B false := add_nonneg (classBound_nn ..) (classBound_nn ..)
  have hd' : 0 ≤ D true + D false := add_nonneg (classBound_nn ..) (classBound_nn ..)
  let δ := fun E : Entry X J => E.exactValue s - E.ruleValue s
  rw [form_sub]
  apply (assembled S A (fun k l i j => δ (W (k,l,i,j))) (fun k e i j => δ (F (k,e,i,j)))
    u v hb' hd' (fun k => (ha k).le) hs ?_ ?_).trans
  · apply mul_le_mul_of_nonneg_right _ (by unfold normP1; positivity)
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) hb')
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hd')
  · intro k l i _ j _
    exact classBound_le s W (bulkDenom A) (fun p => touch p.1 p.2.1)
      (k,l,i,j) (lt_min (ha k) (ha l))
  · intro k e i _ j _
    exact classBound_le s F (edgeDenom A) (fun p => boundary p.1 p.2.1)
      (k,e,i,j) (ha k)

#print axioms form_sub
#print axioms consistency

end NonLocalLib.Application.N11.FractionalRule
