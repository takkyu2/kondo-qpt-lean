module

public import Kondo.TwoPoles

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {g u d s m k b T : ℝ} {A : Op V} {ω : Op V →ₗ[ℝ] ℝ}

namespace Levels

variable (L : Levels A) (w : Weights (Config V))

theorem chi_off (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hs : 0 < s) (he : Eom A o J g u) (i l j : V) (t : Bool)
    (hm : L.avg w (atSite j locZ) = 0) (hl : LineBound L w o g u m k)
    (hb : 0 ≤ b) (hf : ∀ y, |fixedPart (L.avg w) g u j t y| ≤ b) :
    |L.chi w (localLine o j t i) (electrons o t l) s| ≤
      ((b+patchNorm (L.avg w) o g j t)/2) * (qSq J i s + qSq J l s) +
        (k*m/2)*(qSq J i s/s + qSq J l s/s) := by
  rw [L.chi_eq w (localLine o j t) (electrons o t),L.line_R w ho hj hs he j t hm,
    Matrix.add_apply]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  refine (add_le_add (layer_bound hj s (L.line_layer w ho j t hb hf) i l)
    (L.off_remainder w hj hs (hl.2 j t) (hl.1 t) i l)).trans_eq ?_
  ring

theorem tails_off (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hd : 0 < d) (he : Eom A o J g u) (i l j : V) (t : Bool)
    (hm : L.avg w (atSite j locZ) = 0) (hl : LineBound L w o g u m k)
    (hb : 0 ≤ b) (hf : ∀ y, |fixedPart (L.avg w) g u j t y| ≤ b) :
    |tails d (L.chi w (localLine o j t i) (electrons o t l))| ≤
      (b+patchNorm (L.avg w) o g j t) * (kernelNorm J d i + kernelNorm J d l) +
        (k*m/2)*(tails d (fun s => qSq J i s/s) + tails d (fun s => qSq J l s/s)) := by
  have h1 := ((qSq_int hj hd i).add (qSq_int hj hd l)).const_mul
    ((b+patchNorm (L.avg w) o g j t)/2)
  have h2 := ((qSq_div_int hj hd i).add (qSq_div_int hj hd l)).const_mul (k*m/2)
  have hh := tails_abs hd (L.chi_integrable w hd (localLine o j t i) (electrons o t l))
    (h1.add h2) (fun s hs => L.chi_off w ho hj (hd.trans hs) he i l j t hm hl hb hf)
  apply hh.trans_eq
  erw [tails_add hd h1 h2,tails_scale,tails_scale,
    tails_add hd (qSq_int hj hd i) (qSq_int hj hd l),
    tails_add hd (qSq_div_int hj hd i) (qSq_div_int hj hd l),
    tails_qSq hj hd,tails_qSq hj hd]
  ring

end Levels

end Kondo
