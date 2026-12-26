module

public import Kondo.PointChi

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {g u d s : ℝ} {A : Op V}

def occupationSpin (ω : Op V →ₗ[ℝ] ℝ) (i j : V) (t : Bool) :=
  ω (atSite i ((lower t)ᵀ * lower t) * atSite j locZ)

theorem line_product (ω : Op V →ₗ[ℝ] ℝ) (o : V → ℕ) (i j : V) (t : Bool) :
    ω ((localLine o j t i)ᵀ * electrons o t i) = occupationSpin ω i j t := by
  rw [localLine,electrons,transpose_mul,lift_transpose,z_trans,mul_assoc,z_c,
    ← mul_assoc,pair_here]
  rfl

def lowLoss (J : V → V → ℝ) (d m k : ℝ) (i : V) :=
  ((d+m)*(d/((2:ℕ):ℝ)+k)/((2:ℕ):ℝ)) * qSq J i d

def lossR (J : V → V → ℝ) (d m k : ℝ) (i : V) :=
  lowLoss J d m k i + (k*m)*tails d (fun s => qSq J i s/s)

namespace Levels

variable (L : Levels A) {m k T : ℝ}

theorem c_bound (w : Weights (Config V)) (ho : Function.Injective o) (t : Bool) :
    Bound (L.cols w (electrons o t)) 1 := by
  apply bound_exact (by norm_num : (0:ℝ) ≤ 1)
  simp [L.c_iso w ho]

theorem line_bound (w : Weights (Config V)) (ho : Function.Injective o) (j : V) (t : Bool) :
    Bound (L.cols w (localLine o j t)) (1/2) := by
  apply bound_exact (by norm_num : (0:ℝ) ≤ 1/2)
  rw [L.line_iso w ho]
  norm_num

theorem chi_low (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hd : 0 < d) (ht : 0 ≤ T) (htd : T ≤ d/2) (he : Eom A o J g u)
    (i j : V) (t : Bool)
    (hm : L.equilibrium T (atSite j locZ) = 0)
    (hl : LineBound L (L.eqm T) o g u m k) :
    |occupationSpin (L.equilibrium T) i j t -
      tails d (L.chi (L.eqm T) (localLine o j t i) (electrons o t i))| ≤ lowLoss J d m k i := by
  let w := L.eqm T
  have hr := L.cut_low hd ht htd (localLine o j t) (electrons o t) i i
  have hz : L.avg w (anti (localLine o j t i)ᵀ (electrons o t i)) = 0 := by
    rw [electrons,local_right _ _ _ _ (z_c o j i t),electrons_anti ho,ite_eq_left rfl,one_mul]
    exact hm
  dsimp only at hr
  rw [line_product,hz,zero_div,zero_add] at hr
  apply hr.trans
  have hx := L.one_leg hj hd (L.on_c w hj he t) (L.c_bound w ho t) (hl.1 t) i
  have hy := L.one_leg hj hd (L.on_spin w hj he j t) (L.line_bound w ho j t) (hl.2 j t) i
  have hv := mul_le_mul hy hx (mul_nonneg hd.le (len_pos _))
    ((mul_nonneg hd.le (len_pos _)).trans hy)
  rw [lowLoss,Nat.cast_ofNat,qSq_len]
  unfold w at hv
  linarith

theorem occupation_response (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hb : bipartite J η) (hd : 0 < d) (ht : 0 ≤ T) (htd : T ≤ d/2)
    (he : Eom A o J g u) (i j : V) (t : Bool)
    (hm : L.equilibrium T (atSite j locZ) = 0)
    (hl : LineBound L (L.eqm T) o g u m k) :
    |occupationSpin (L.equilibrium T) i j t +
      2 * leading J η (fixedPart (L.equilibrium T) g u j t) d i| ≤
        lossR J d m k i + patchNorm (L.equilibrium T) o g j t * (2*kernelNorm J d i) := by
  have hh := L.chi_total (L.eqm T) ho hj hb hd he i j t hm hl
  have hr := L.chi_low ho hj hd ht htd he i j t hm hl
  rw [abs_le] at hh hr ⊢
  unfold lossR equilibrium at *
  constructor <;> linarith

end Levels

end Kondo
