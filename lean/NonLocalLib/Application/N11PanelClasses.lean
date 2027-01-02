module

public import NonLocalLib.Application.N11PanelBounds
public import NonLocalLib.Application.N11QuadratureCounts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite collections of quadrature panels and four computable entry maxima. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.FractionalRule
open MeasureTheory Finset Real
open N11.Elements

variable {X : Type*} [MeasurableSpace X] {I J : Type*} [Fintype I] [Fintype J]

structure Entry (X J : Type*) [MeasurableSpace X] where
  coefficient : J → ℝ
  panel : J → Panel X

def Entry.exactValue (E : Entry X J) (s : ℝ) :=
  ∑ j, E.coefficient j * (E.panel j).value s (E.panel j).left

def Entry.ruleValue (E : Entry X J) (s : ℝ) :=
  ∑ j, E.coefficient j * (E.panel j).value s (E.panel j).right

def Entry.bound (E : Entry X J) (s : ℝ) :=
  ∑ j, |E.coefficient j| * (E.panel j).cost s

theorem Entry.estimate (E : Entry X J) (s : ℝ) :
    |E.exactValue s - E.ruleValue s| ≤ E.bound s := by
  rw [Entry.exactValue,Entry.ruleValue,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro j _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left ((E.panel j).estimate s).2.2 (abs_nonneg _)

def maximum (f : I → ℝ) : ℝ :=
  (insert 0 (univ.image f)).sup' (insert_nonempty ..) id

theorem maximum_nn (f : I → ℝ) : 0 ≤ maximum f :=
  le_sup' id (mem_insert_self ..)

theorem le_maximum (f : I → ℝ) (i : I) : f i ≤ maximum f :=
  le_sup' id (mem_insert_of_mem (mem_image_of_mem f (mem_univ i)))

def classBound (s : ℝ) (E : I → Entry X J) (area : I → ℝ) (touch : I → Bool)
    (b : Bool) : ℝ :=
  maximum (fun i => if touch i = b then (E i).bound s / area i else 0)

theorem classBound_nn (s : ℝ) (E : I → Entry X J) (area : I → ℝ) (touch : I → Bool)
    (b : Bool) : 0 ≤ classBound s E area touch b := maximum_nn _

theorem classBound_le (s : ℝ) (E : I → Entry X J) (area : I → ℝ) (touch : I → Bool)
    (i : I) (ha : 0 < area i) :
    |(E i).exactValue s - (E i).ruleValue s| ≤
      (classBound s E area touch true + classBound s E area touch false) * area i := by
  apply ((E i).estimate s).trans
  rw [← div_le_iff₀ ha]
  have h : (E i).bound s / area i ≤ classBound s E area touch (touch i) := by
    unfold classBound
    simpa using le_maximum (fun j => if touch j = touch i then
      (E j).bound s / area j else 0) i
  cases h₀ : touch i
  · rw [h₀] at h
    exact h.trans (le_add_of_nonneg_left (classBound_nn ..))
  · rw [h₀] at h
    exact h.trans (le_add_of_nonneg_right (classBound_nn ..))

-- claim: N11-t10@2
/-- An area or perimeter budget and an individual lower size bound
give the cell or trace count, respectively. -/
theorem count_from_measure (A : I → ℝ) {c n P : ℝ} (hc : 0 < c) (hn : 0 ≤ n)
    (h : ∀ i, c ≤ A i * n) (hP : ∑ i, A i ≤ P) :
    (Fintype.card I : ℝ) ≤ P*n/c := by
  rw [le_div_iff₀ hc]
  have hb := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_const,card_univ,nsmul_eq_mul,← sum_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hP hn)

#print axioms Entry.estimate
#print axioms classBound_le
#print axioms count_from_measure

end NonLocalLib.Application.N11.FractionalRule
