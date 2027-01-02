module

public import NonLocalLib.Application.H5PathLawLagging
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# H5 · Completing the lagging law at impossible ages

A zero denominator in (3.2) gives zero mass in (3.3). At exactly
these states keep the position and let the age increase. The base
time is fixed along this trajectory, so the tail stays null.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set H5 H5RoundTwo ProbabilityTheory
open scoped ENNReal NNReal Classical

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {a s t v : ℝ} {x : X}
    {z : X × ℝ} {A : Action (Phase X)} {L : Family X}
    {f : Payoff X} {C : ℝ} {J : X × ℝ → Flow X}
    {K : JumpLaw X} {du : Measure ℝ≥0}

def supportedAge (K : JumpLaw X) (s : ℝ) (x : X) (v : ℝ) : Prop :=
  v = 0 ∨ 0 < K (x,s-v) (tail v)

def filled (K : JumpLaw X) (L : Family X) (s t : ℝ) (f : Payoff X) : Payoff X :=
  fun x v => if supportedAge K s x v then advance K L s t f x v else f x (v+(t-s))

omit [NormedAddCommGroup X] [BorelSpace X] [ProperSpace X] in
theorem stays_impossible (hs : a ≤ s) (hv : 0 ≤ v)
    (h : ¬supportedAge K a x v) : ¬supportedAge K s x (v+(s-a)) := by
  have hne : v ≠ 0 := fun hz => h (Or.inl hz)
  have hp := hv.lt_of_ne hne.symm
  rintro (hz|ht)
  · linarith
  rw [show s-(v+(s-a)) = a-v by ring] at ht
  exact h (Or.inr (ht.trans_le (measure_mono (fun q hq =>
    show v ≤ q.2 from (show v ≤ v+(s-a) by linarith).trans hq))))

theorem JumpStarts.observed (h : JumpStarts L J du K) (hc : Canonical A L)
    (hz : z.2 ≤ s) :
    ∀ᵐ p ∂L z, Function.uncurry (filled K L s t f) (pair true s p) =
      Function.uncurry (advance K L s t f) (pair true s p) := by
  filter_upwards [h.support hc hz] with p hp
  have hg : supportedAge K s (pair true s p).1 (pair true s p).2 := by
    unfold supportedAge
    rw [show ((pair true s p).1,s-(pair true s p).2) = tip true s p by simp [pair]]
    exact hp
  exact ite_eq_left hg

theorem JumpStarts.fresh_filled (h : JumpStarts L J du K) (hc : Canonical A L)
    (ha : a ≤ s) (x : X) :
    start L true a s (filled K L s t f) x = start L true a s (advance K L s t f) x :=
  integral_congr_ae (h.observed hc (z:=(x,a)) ha)

theorem JumpStarts.insensitive (h : JumpStarts L J du K) (hc : Canonical A L)
    (ha : a ≤ s) (x : X) :
    advance K L a s (filled K L s t f) x v =
    advance K L a s (advance K L s t f) x v := by
  let O := endpoint (start L true) s
  let M := fun y => K (y,a-v)
  change H5.lagging M O (s-a) (filled K L s t f) x v =
    H5.lagging M O (s-a) (advance K L s t f) x v
  unfold H5.lagging
  split
  · unfold O endpoint
    exact h.fresh_filled hc (by linarith) _
  congr 1
  apply integral_congr_ae
  let w := v+(s-a)
  have hs : ∀ᵐ q ∂(K (x,a-v)).restrict (tail v), w ≤ q.2 →
      supportedAge K s x w := by
    by_cases he : 0 < K (x,a-v) (tail w)
    · refine ae_of_all _ fun _ _ => Or.inr ?_
      rwa [show s-w = a-v by unfold w; ring]
    have hn : K (x,a-v) (tail w) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp he)
    have hn' : ∀ᵐ q ∂K (x,a-v), q ∉ tail w := by
      rw [ae_iff]
      simp only [not_not]
      exact hn
    filter_upwards [ae_restrict_of_ae hn'] with q hq
    exact fun hv => False.elim (hq hv)
  filter_upwards [hs] with q hq
  unfold H5.reward
  split
  · unfold O endpoint
    exact h.fresh_filled hc (by linarith) _
  exact ite_eq_left (hq (by unfold w; linarith))

-- claim: H5-t3-2@2
/-- The amended transition satisfies Chapman–Kolmogorov on the entire
nonnegative age space, including initial states of zero tail mass. -/
theorem JumpStarts.filled_compose (h : JumpStarts L J du K) (hc : Canonical A L)
    (ha : a ≤ s) (hs : s ≤ t) (hf : Measurable (Function.uncurry f))
    (hb : ∀ z, |Function.uncurry f z| ≤ C) (x : X) (hv : 0 ≤ v) :
    filled K L a s (filled K L s t f) x v = filled K L a t f x v := by
  by_cases he : supportedAge K a x v
  · have he' (w : ℝ) (g : Payoff X) : filled K L a w g x v = advance K L a w g x v :=
      ite_eq_left he
    rw [he',he',h.insensitive hc ha,h.compose hc ha hs hf hb _ hv]
  have hn := stays_impossible ha hv he
  simp only [filled,ite_eq_right he,ite_eq_right hn]
  rw [show v+(s-a)+(t-s) = v+(t-a) by ring]

namespace JumpStarts
#print axioms filled_compose
end JumpStarts

end NonLocalLib.Application.H5Path
