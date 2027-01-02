module

public import NonLocalLib.Application.I4FifthClosed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I4 · Trial closure and support on bounded open sets

Published Theorem 2 and the trial class in Section 3.2. A dense open
set may have very small measure. Even a smooth compactly supported
field in its closure can fail the necessary condition for convergence.
Exterior injectivity survives this obstruction.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I4.Exterior

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open FourierTransform TemperedDistribution Real
open scoped SchwartzMap ComplexConjugate ContDiff
open RadialDerivative FractionalObservation I3.Moment I3.Exterior Optimality
variable {n : ℕ} {s : ℝ}
local notation "X" => Space n
variable {U W : Set (Space n)}

theorem small_trial [NeZero n] (hs : 0 ≤ s) :
    ∃ (U : Set X) (φ : 𝓢(X,ℂ)), IsOpen U ∧ U.Nonempty ∧
      U ⊆ ball 0 3 ∧ Test (closure U) φ ∧ testData s φ ∉ space s U := by
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense X
  obtain ⟨V,hDV,ho,hv⟩ := D.exists_isOpen_lt_of_lt (μ := volume)
    (volume (ball (0 : X) 1)) (by
      rw [hD.measure_zero volume]
      exact measure_ball_pos volume 0 one_pos)
  let U := ball (0 : X) 3 ∩ V
  have hu : IsOpen U := isOpen_ball.inter ho
  have hsu : ball (0 : X) 3 ⊆ closure U := by
    intro x hx
    exact isOpen_ball.inter_closure ⟨hx, (hd.mono hDV) x⟩
  have hne : U.Nonempty := by
    exact closure_nonempty_iff.mp ⟨0,hsu (mem_ball_self (by norm_num))⟩
  let b : ContDiffBump (0 : X) := ⟨1,2,one_pos,by norm_num⟩
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ b) := b.hasCompactSupport.comp_left rfl
  have hf : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ b) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let φ := hc.toSchwartzMap hf
  have hφ : tsupport φ ⊆ tsupport b := by
    apply closure_mono
    intro x hx he
    apply hx
    change Complex.ofRealCLM (b x) = 0
    rw [he,map_zero]
  rw [b.tsupport_eq] at hφ
  refine ⟨U,φ,hu,hne,inter_subset_left,⟨hc,hφ.trans
    ((closedBall_subset_ball (show b.rOut < 3 by change (2:ℝ) < 3; norm_num)).trans hsu)⟩,?_⟩
  intro h
  have ha := support_field hs hu.measurableSet (⟨testData s φ,h⟩ : space s U)
  change ∀ᵐ x ∂volume, x ∉ U → field s (testData s φ) x = 0 at ha
  rw [field_test hs] at ha
  apply hv.not_ge
  apply measure_mono_ae
  filter_upwards [ha,φ.coeFn_toLp (p:=2) two_ne_zero volume] with x hx he hx'
  by_contra hn
  have hz := hx (fun h => hn h.2)
  rw [he] at hz
  change Complex.ofRealCLM (b x) = 0 at hz
  rw [b.one_of_mem_closedBall (ball_subset_closedBall hx')] at hz
  simp at hz

-- claim: I4-t2@2
/-- A supported smooth target on a bounded open domain with a separated
observation ball has unique exterior data inversion but cannot be the
strong limit of any family of the indicated minimizers. -/
theorem support_obstruction (n : ℕ) [NeZero n] (hs : 0 < s) (hl : s < 1) :
    ∃ (U W : Set (Space n)) (φ : 𝓢(Space n,ℂ)),
      IsOpen U ∧ U.Nonempty ∧ Bornology.IsBounded U ∧ IsOpen W ∧ W.Nonempty ∧
      Disjoint (closure U) (closure W) ∧ Test (closure U) φ ∧
      let v := testData s φ
      (∀ u : Data (Space n), Off (realize s u) W → observe s W u = observe s W v → u = v) ∧
      (∀ a > 0, ∃! w, IsMinOn (objective s U W v a) Set.univ w) ∧
      (∀ w : ℝ → space s U, (∀ a > 0, IsMinOn (objective s U W v a) Set.univ (w a)) →
        ¬ Tendsto (fun a => (w a : Data (Space n))) (𝓝[>] 0) (𝓝 v)) := by
  obtain ⟨U,φ,ho,hn,hU,hφ,hbad⟩ := small_trial (n := n) hs.le
  obtain ⟨y,hy⟩ := exists_norm_eq (Space n) (show (0:ℝ) ≤ 5 by norm_num)
  let W := ball y 1
  have hw : W.Nonempty := ⟨y,mem_ball_self one_pos⟩
  have hd : Disjoint (closure U) (closure W) := by
    apply disjoint_left.mpr
    intro z hz hz'
    have hu := closure_mono hU hz
    rw [closure_ball _ (by norm_num)] at hu
    unfold W at hz'
    rw [closure_ball _ one_ne_zero] at hz'
    have h := dist_triangle 0 z y
    rw [dist_comm 0 z,dist_comm 0 y,dist_zero_right y] at h
    linarith [mem_closedBall.mp hu,mem_closedBall.mp hz']
  have h₁ := hd.mono_right (subset_closure (s := W))
  have hv : Off (realize s (testData s φ)) W :=
    fun _ hc ht => supported h₁ (⟨_,test_mem s hφ⟩ : space s (closure U)) ⟨hc,ht⟩
  obtain ⟨hi,hm,ht⟩ := reconstruction hs hl isOpen_ball hw
    (h₁.mono_left subset_closure) (testData s φ) hv
  exact ⟨U,W,φ,ho,hn,isBounded_ball.subset hU,isOpen_ball,hw,hd,hφ,hi,hm,
    fun w h h' => hbad ((ht w h).mp h')⟩

#print axioms support_obstruction

end NonLocalLib.Application.I4.Exterior
