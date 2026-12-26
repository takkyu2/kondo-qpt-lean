module

public import Kondo.SlopeCoeff

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

open Kondo.Flow Resp

variable {U : Matrix V V ℝ} {e y : V → ℝ} {m t : ℝ}

open Real

variable {a b d : ℝ} {x : V}

variable {η : V → ℝ}

variable {ℓ v : ℝ} {K : V → V → ℝ}

def integralErr (g ℓ n s : ℝ) :=
  (3*n)*((0.00002*g^2)*s + (0.00104*g)*s^2/2 + 0.025*s^3/3)*ℓ^2

theorem integralErr_deriv (g ℓ n s : ℝ) :
    HasDerivAt (integralErr g ℓ n) (3*(n*err g ℓ s)) s := by
  have hv := hasDerivAt_id' s
  have h1 := hv.const_mul (0.00002*g^2)
  have h2 := ((hv.pow 2).const_mul (0.00104*g)).div_const 2
  have h3 := ((hv.pow 3).const_mul 0.025).div_const 3
  convert (((h1.add h2).add h3).const_mul (3*n)).mul_const (ℓ^2) using 1
  · rfl
  unfold err
  ring

theorem integralErr_end (n : ℝ) (hn : 0 ≤ n) (h : Small g ℓ) :
    integralErr g ℓ n g - integralErr g ℓ n 0 ≤ 0.02664*n*g^3*ℓ^2 := by
  unfold integralErr
  have hg := h.pos
  linarith only [show 0 ≤ n*g^3*ℓ^2 by positivity]

theorem WeakBox.slope (h : WeakBox J g ℓ)
    (hE : FreeModes J U e) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hs : 0 ≤ s) (i : V) (hm : moveCost J K (g/20) i ≤ 0.015*g*ℓ) :
    slopeLoss J K s 0 (g/20) (0.4375*s) (0.519*s+0.001*g)
      (bandLoss U e (10/g) 0 (0.4375*s)) i ≤ err g ℓ s := by
  simp only [slopeLoss,Nat.cast_ofNat,mul_zero,zero_mul,add_zero]
  exact h.full hj hp hs (h.band_sharp hE hj hp hs i) i hm

theorem WeakBox.rate (h : WeakBox J g ℓ)
    (hE : FreeModes J U e) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hk : ∀ i, incidence K η i ≤ 1) (hm : ∀ i, moveCost J K (g/20) i ≤ 0.015*g*ℓ) :
    RateBound J K η g 0 U e (integralErr g ℓ (Fintype.card V)) := by
  refine ⟨continuous_iff_continuousAt.mpr fun _ =>
    (integralErr_deriv _ _ _ _).continuousAt,fun s hs => ?_⟩
  refine ⟨_,integralErr_deriv _ _ _ _,0.001*g,10/g,0,g/20,0.4375*s,0.519*s+0.001*g,
    zero_le_one.trans h.strip,h.mid.1,?_,h.source hE hj hp hs le_rfl,?_⟩
  · intro i
    rw [Nat.cast_ofNat,Nat.cast_ofNat]
    have hh := mul_le_mul_of_nonneg_left (hk i) (sq_nonneg g)
    linarith only [hh,mul_le_mul_of_nonneg_left h.tiny h.pos.le,h.pos]
  rw [Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (sum_le_sum fun i _ => h.slope hE hj hp hs.1 i (hm i)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem WeakBox.matching (h : WeakBox J g ℓ)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η) :
    (∀ i, incidence (freeK J (g/20)) η i ≤ 1) ∧
      ∀ i, moveCost J (freeK J (g/20)) (g/20) i ≤ 0.015*g*ℓ := by
  constructor
  · intro i
    rw [free_incidence hj hp h.mid.1]
    exact (h.ker i).trans (by norm_num)
  intro i
  simp only [moveCost,sub_self,abs_zero,sum_const_zero]
  exact mul_nonneg (by have := h.pos; positivity) h.nonneg

end DOS

end Kondo
