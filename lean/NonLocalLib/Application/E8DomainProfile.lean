module

public import NonLocalLib.Application.E8DomainRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive profile, boundary lower estimate and both convergence laws for the two Green exponents. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : X → X → ℝ}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
    {e : X → Y} {J : Y → ℝ} {F : X → ℝ} {s γ a b C m K : ℝ}
    {Φ S : X → ℝ}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {E : Energy μ H} {u : ℝ → X → ℝ}

theorem Strong.nonzero_active (hu : Strong E G m u)
    (hz : ∃ t > (0:ℝ), ¬ (u t =ᵐ[μ] 0)) : Active μ u := by
  obtain ⟨t,ht,hn⟩ := hz
  have hp : 0 ≤ᵐ[μ] u t := hu.good.mono fun _ h => h.positive t ht
  refine ⟨t,ht,(integral_nonneg_of_ae hp).lt_of_ne ?_⟩
  intro h
  exact hn ((integral_eq_zero_iff_of_nonneg_ae hp (hu.int t ht)).mp h.symm)

variable [IsFiniteMeasure μ]

-- claim: E8-t2-3@2
/-- The lower half of the Green estimate gives a strictly positive
multiple of the ground state beneath the profile power. -/
theorem profile_floor (hm : 1 < m) (hμ : μ ≠ 0)
    (k : KernelBounds μ G e Φ s γ a b C)
    (hk : Green μ G K) (hS : PositiveProfile μ G m S) :
    ∃ c > (0:ℝ), ∀ x, c*Φ x ≤ S x ^ m := by
  obtain ⟨A,hA⟩ := k.bounded
  obtain ⟨M,hb⟩ := hS.bound
  have hΦ : Box Φ A := ⟨k.weight,fun x => ⟨(k.positive x).le,hA x⟩⟩
  have hi : Integrable (fun y => Φ y * S y) μ :=
    (hΦ.integrable μ).mul_bdd hb.meas.aestronglyMeasurable (Eventually.of_forall hb.norm)
  let L := ∫ y, Φ y*S y ∂μ
  have hp (y : X) := mul_pos (k.positive y) (hS.pos y)
  have hL : 0 < L := by
    refine (integral_nonneg (fun y => (hp y).le)).lt_of_ne ?_
    intro hh
    let := ae_neBot.mpr hμ
    obtain ⟨y,hy⟩ := ((integral_eq_zero_iff_of_nonneg (fun y => (hp y).le) hi).mp hh.symm).exists
    exact (hp y).ne' hy
  have h₀ := sub_pos.mpr hm
  refine ⟨a*L/(m-1),div_pos (mul_pos k.lower hL) h₀,?_⟩
  intro x
  have he : a*Φ x * L ≤ potential μ G S x := by
    unfold L potential
    rw [← integral_const_mul]
    refine integral_mono_ae (hi.const_mul _) (hk.pair hb x) ?_
    filter_upwards [k.estimates x] with y hy
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hy.2.1 (hS.pos y).le
  rw [hS.identity x] at he
  rw [div_mul_eq_mul_div, div_le_iff₀ h₀]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using he

variable [Nontrivial Y]

-- claim: E8-t2-3@2
/-- The two estimates (17) and uniqueness in (16), directly from the
bounded-domain Green inequalities and the strong equation. -/
theorem domain_profile (hm : 1 < m)
    (k : KernelBounds μ G e Φ s 1 a b C ∨ KernelBounds μ G e Φ s s a b C)
    (hi : InverseOnBounded E G) (hu : Strong E G m u)
    (hz : ∃ t > (0:ℝ), ¬ (u t =ᵐ[μ] 0)) :
    ∃ S, PositiveProfile μ G m S ∧ (∀ T, PositiveProfile μ G m T → T = S) ∧
      (∃ c > (0:ℝ), ∀ x, c*Φ x ≤ S x ^ m) ∧
      Strong E G m (separated m S) ∧ Active μ (separated m S) ∧
      (∀ T, Strong E G m (separated m T) → Active μ (separated m T) → T =ᵐ[μ] S) ∧
      ∀ U, Strong E G m U → (∃ t > (0:ℝ), ¬ (U t =ᵐ[μ] 0)) →
        Tendsto (fun τ => ENNReal.ofReal (τ^(exponent m)) *
          eLpNorm (U τ-separated m S τ) ⊤ μ) atTop (𝓝 0) ∧
        Tendsto (fun t => eLpNorm (v m U (exp t)-S) ⊤ μ) atTop (𝓝 0) := by
  have ha := hu.nonzero_active hz
  have hμ : μ ≠ 0 := by
    obtain ⟨t,_,ht⟩ := ha
    intro hh
    simp [hh] at ht
  obtain ⟨γ,hk⟩ : ∃ γ, KernelBounds μ G e Φ s γ a b C := k.elim
    (fun h => ⟨1,h⟩) (fun h => ⟨s,h⟩)
  obtain ⟨K,hG⟩ := hk.green
  obtain ⟨S,hS,huniq,h₁,h₂,h₃,hr⟩ := theorem23 hm hG hi hu ha
  exact ⟨S,hS,huniq,profile_floor hm hμ hk hG hS,h₁,h₂,h₃,
    fun U hU hn => hr U hU (hU.nonzero_active hn)⟩

#print axioms Strong.nonzero_active
#print axioms profile_floor
#print axioms domain_profile

end NonLocalLib.Application.E8Fifth
