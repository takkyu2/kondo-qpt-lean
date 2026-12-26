module

public import Kondo.MainTerm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {g u d s : ℝ} {A : Op V}

def fixedPart (ω : Op V →ₗ[ℝ] ℝ) (g u : ℝ) (j : V) (t : Bool) (y : V) :=
  ω (atSite y (diagForce g u t) * atSite j locZ)

def spinPatch (ω : Op V →ₗ[ℝ] ℝ) (o : V → ℕ) (g : ℝ) (j : V) (t : Bool) (x : V) :=
  (g/((2:ℕ):ℝ)) * ω ((c o x t)ᵀ * atSite j (comm locZ (turn t)) * c o j (!t))

def patchNorm (ω : Op V →ₗ[ℝ] ℝ) (o : V → ℕ) (g : ℝ) (j : V) (t : Bool) :=
  len fun x => (spinPatch ω o g j t x : ℂ)

namespace Levels

variable (L : Levels A) (w : Weights (Config V)) {m k : ℝ}

theorem vertex_split (ho : Function.Injective o) (j : V) (t : Bool) :
    (L.cols w (localLine o j t))ᴴ * L.cols w (sources o g u t) =
      diagonal (fun y => (fixedPart (L.avg w) g u j t y : ℂ)) +
      patchCol (spinPatch (L.avg w) o g j t) j := by
  ext x y
  rw [L.line_vertex w ho,Matrix.add_apply]
  by_cases hy : y = j
  · subst y
    by_cases hx : x = j <;> simp [patchCol,fixedPart,spinPatch,hx]
  by_cases hx : x = y <;> simp [patchCol,fixedPart,hx,hy]

theorem chi_point (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hb : bipartite J η) (hs : 0 < s) (he : Eom A o J g u) (i j : V) (t : Bool)
    (hm : L.avg w (atSite j locZ) = 0) (hl : LineBound L w o g u m k) :
    |L.chi w (localLine o j t i) (electrons o t i) s -
        mainTerm J η (fixedPart (L.avg w) g u j t) i s| ≤
      patchNorm (L.avg w) o g j t * qSq J i s +
        (k*m)*(qSq J i s/s) := by
  rw [chi_eq L w (localLine o j t) (electrons o t),L.line_R w ho hj hs he j t hm,
    L.vertex_split w ho,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Matrix.add_apply,
    main_matrix hj hb hs,Complex.add_re,Complex.add_re,Complex.ofReal_re,add_assoc,
    add_sub_cancel_left]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact (Complex.abs_re_le_norm _).trans (patch_bound hj _ _ _ _)
  apply (Complex.abs_re_le_norm _).trans
  exact (L.remainder w hj hs (hl.2 j t) (hl.1 t) i).trans_eq (by rw [qSq_len]; ring)

theorem chi_total (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hb : bipartite J η) (hd : 0 < d) (he : Eom A o J g u) (i j : V) (t : Bool)
    (hm : L.avg w (atSite j locZ) = 0) (hl : LineBound L w o g u m k) :
    |tails d (L.chi w (localLine o j t i) (electrons o t i)) +
        2 * leading J η (fixedPart (L.avg w) g u j t) d i| ≤
      patchNorm (L.avg w) o g j t * (2 * kernelNorm J d i) +
        (k*m)*tails d (fun s => qSq J i s/s) := by
  have hf := L.chi_integrable w hd (localLine o j t i) (electrons o t i)
  have ha := main_int hj hd η (fixedPart (L.avg w) g u j t) i
  have h1 := (qSq_int hj hd i).const_mul (patchNorm (L.avg w) o g j t)
  have h2 := (qSq_div_int hj hd i).const_mul (k*m)
  have hh := tails_abs
    (f := fun s => L.chi w (localLine o j t i) (electrons o t i) s -
      mainTerm J η (fixedPart (L.avg w) g u j t) i s)
    (h := fun s => patchNorm (L.avg w) o g j t * qSq J i s + k*m*(qSq J i s/s))
    hd (hf.sub ha) (h1.add h2) (fun s hs =>
    L.chi_point w ho hj hb (hd.trans hs) he i j t hm hl)
  rw [tails_sub hd hf ha,tails_main hj hd,sub_neg_eq_add,tails_add hd h1 h2,
    tails_scale d _ (qSq J i),tails_scale d (k*m) (fun s => qSq J i s/s),tails_qSq hj hd] at hh
  exact hh

end Levels

end Kondo
