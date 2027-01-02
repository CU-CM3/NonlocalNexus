module

public import NonLocalLib.Application.H5PathJointDistribution

/-!
# H5 · The initial atom of the joint law

The occupation of one clock level is zero even at the starting level.
Separate that boundary value before substituting the density of
continuous passages from Proposition 2.2.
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

def jointJumpIntegral (P : Measure (Path X)) (du : Measure ℝ≥0) (K : JumpLaw X)
    (s t : ℝ) (j : Joint X → ℝ) :=
  ∫ z in {z | z.2 ∈ Icc s t},
    ∫ q in tail (t-z.2), j (z.1,z.1+q.1,t-z.2,q.2-(t-z.2)) ∂K z
    ∂occupation P du

def jointDiagonalIntegral (dx : Measure X) (γ u : X → ℝ) (j : Joint X → ℝ) :=
  ∫ y, j (y,y,0,0) * γ y * u y ∂dx

-- claim: H5-t2-3@2
/-- The jump integral on the initial slice vanishes for every test.
With zero drift the unsplit formula would therefore give zero even on
the constant test one, whereas the joint process has unit mass. -/
theorem initial_discrepancy [SFinite du] [NullSingletonClass du]
    (hc : Canonical A L) (x : X) (s : ℝ) (K : JumpLaw X) (dx : Measure X) (u : X → ℝ) :
    (∀ j, jointJumpIntegral (L (x,s)) du K s s j = 0) ∧
    (∫ _p, (1:ℝ) ∂L (x,s)) ≠
      jointDiagonalIntegral dx (fun _ => 0) u (fun _ => 1) +
      jointJumpIntegral (L (x,s)) du K s s (fun _ => 1) := by
  have := (hc.laws (x,s)).prob
  have hn : occupation (L (x,s)) du {z | z.2 ∈ Icc s s} = 0 := by
    simpa only [Icc_self,mem_singleton_iff] using occupation_null (du:=du) (hc.regular (x,s)) s
  have h0 (j : Joint X → ℝ) : jointJumpIntegral (L (x,s)) du K s s j = 0 := by
    rw [jointJumpIntegral,Measure.restrict_eq_zero.mpr hn,integral_zero_measure]
  exact ⟨h0,by simp [h0,jointDiagonalIntegral]⟩

-- claim: H5-t2-3@2
/-- At all calendar times the diagonal contribution is the restricted
hitting law. At a strictly later time one may use the density formula
of Proposition 2.2. At the initial time the separate atom is forced. -/
theorem joint_with_origin [SFinite du] [NullSingletonClass du] (hc : Canonical A L)
    (hmL : Measurable L) (x : X) (hst : s ≤ t)
    (hK : Marks K) (hl : LevySystem (L (x,s)) du K univ)
    {j : Joint X → ℝ} (hj : Measurable j) (hb : ∀ z, |j z| ≤ C) :
    (∀ᵐ p ∂L (x,s), joint s p = (x,x,0,0)) ∧
    (∀ f, jointJumpIntegral (L (x,s)) du K s s f = 0) ∧
    ((∫ p, j (joint t p) ∂L (x,s)) =
      (∫ p in exactHit t, j ((tip true t p).1,(tip true t p).1,0,0) ∂L (x,s)) +
        jointJumpIntegral (L (x,s)) du K s t j) ∧
    ∀ (dx : Measure X) (γ u : X → ℝ),
      (s < t → ∀ g : X → ℝ, Measurable g → (∀ y, |g y| ≤ C) →
        (∫ p in exactHit t, g (tip true t p).1 ∂L (x,s)) =
          ∫ y, g y * γ y * u y ∂dx) →
      (∫ p, j (joint t p) ∂L (x,s)) =
        if t = s then j (x,x,0,0) else
          jointDiagonalIntegral dx γ u j + jointJumpIntegral (L (x,s)) du K s t j := by
  have := (hc.laws (x,s)).prob
  have h := hc.data hmL
  have hr : ∀ᵐ p ∂L (x,s), Regular p ∧ (p 0).2 = s :=
    (hc.regular _).and ((hc.laws _).initial.mono fun _ hp => congrArg Prod.snd hp)
  have he := law_joint hr hst (h.raw.quasi _) (h.usual _) (h.adapted _) hK
    hl.summable hl.compensates hj hb
  refine ⟨hc.at_origin _ _,(initial_discrepancy (du:=du) hc x s K
    (0 : Measure X) (fun _ => 0)).1,he,?_⟩
  intro dx γ u hd
  split
  · subst t
    have hconst : (fun p => j (joint s p)) =ᵐ[L (x,s)] fun _ => j (x,x,0,0) :=
      (hc.at_origin x s).mono fun _ hp => congrArg j hp
    rw [integral_congr_ae hconst,integral_const]
    simp
  · have hlt : s < t := hst.lt_of_ne (Ne.symm ‹_›)
    exact (distribution23 hc hmL x hlt hK hl dx γ u (hd hlt) hj hb).2

#print axioms initial_discrepancy
#print axioms joint_with_origin

end NonLocalLib.Application.H5Path
