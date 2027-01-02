module

public import NonLocalLib.Application.C9EmbeddingSobolev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A real Bessel preimage from the weighted Fourier norm and a scale of higher integrability. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators FourierTransform
open scoped RealInnerProductSpace ComplexConjugate ContDiff

variable {n : ℕ} {s t b : ℝ}
local notation "X" => C9.Space n

/-- Real-valued data keep the symmetry needed to invert the Fourier
transform after multiplying by the unbounded positive-order weight. -/
theorem weighted_preimage {u : Field n}
    (hi : Integrable (fun ξ => (1+freqSq ξ)^s * ‖trans n u ξ‖^2)) :
    Bessel s u := by
  let F := fun ξ => (bessel s ξ)⁻¹ * trans n u ξ
  have hmeas : Measurable F := by
    have hc : Measurable (fun ξ : X => bessel s ξ) := by unfold bessel mask freqSq; fun_prop
    exact hc.inv.mul (Lp.stronglyMeasurable _).measurable
  have hm : MemLp F 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2
    convert hi using 1
    funext ξ
    rw [show F ξ = _ from rfl,norm_mul,norm_inv,mul_pow,bessel,Complex.norm_real,
      Real.norm_of_nonneg (mask_pos s ξ).le,inv_pow,mask_sq,inv_inv]
  let w := hm.toLp F
  have hw : ⇑w =ᵐ[volume] F := hm.coeFn_toLp
  have hh : Herm w := by
    filter_upwards [hw,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hw,
      trans_herm u] with ξ hx hy hv
    rw [hx,hy]
    change (bessel s ξ)⁻¹ * trans n u ξ = conj ((bessel s (-ξ))⁻¹ * trans n u (-ξ))
    rw [map_mul,map_inv₀,← hv]
    simp only [bessel,mask,freqSq,norm_neg,Complex.conj_ofReal]
  refine ⟨decode n w,?_⟩
  rw [decode_right hh]
  filter_upwards [hw] with ξ h
  rw [h]
  exact (mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (mask_pos s ξ).ne') _).symm

theorem bessel_stack (hs : 0 ≤ s) (ht : 0 ≤ t) (u : Field n) :
    J n (s+t) u = J n s (J n t u) := by
  apply trans_inj
  apply Lp.ext
  filter_upwards [(bessel_symbol (add_nonneg hs ht)).apply u,
    (bessel_symbol hs).apply (J n t u), (bessel_symbol ht).apply u] with x hx hy hz
  have h : bessel (s+t) x = bessel s x * bessel t x := by
    have hp : 0 < 1+freqSq x := by unfold freqSq; positivity
    rw [bessel,bessel,bessel,mask,mask,mask,← Complex.ofReal_mul,← Real.rpow_add hp]
    congr 2
    ring
  dsimp only [J] at *
  rw [hx,hy,hz,h,mul_assoc]

/-- Trading t derivatives gives the exact Sobolev exponent, with the
result expressed in the physical convolution range. -/
theorem trade_order [NeZero n] {u : Field n} (h : Bessel s u)
    (ht : 0 < t) (ht' : t < 1) (hs : t < s) (hd : t*2 < (n:ℝ)) :
    BesselRange (s-t) u (ENNReal.ofReal (Embedding.starP n t 2)) := by
  obtain ⟨w,rfl⟩ := (image (ht.trans hs).le u).mp h
  have H : BesselRange t (J n t w) 2 := (range_iff ht _).2 ((image ht.le _).2 ⟨w,rfl⟩)
  have h₂ : ENNReal.ofReal (2:ℝ) = 2 := by norm_num
  let : Fact (1 ≤ ENNReal.ofReal (2:ℝ)) := ⟨by rw [h₂]; norm_num⟩
  obtain ⟨_,_,h₀⟩ := Embedding.fractional_sobolev ht ht' (by norm_num : (1:ℝ) < 2) hd
  obtain ⟨_,_,hp,_⟩ := h₀ (J n t w) (by rw [h₂]; exact H)
  refine ⟨J n t w,hp,?_⟩
  have hpos := sub_pos.mpr hs
  have he : J n s w = J n (s-t) (J n t w) := by
    rw [← bessel_stack hpos.le ht.le,sub_add_cancel]
  rw [he,← Gop_eq n hpos]
  exact Gop_ae hpos _ _

#print axioms weighted_preimage
#print axioms bessel_stack
#print axioms trade_order

end NonLocalLib.Application.C9.Dirichlet
