module

public import Kondo.TableIdentity

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ}
variable {η : V → ℝ} {g h dt : ℝ} {n : ℕ} {E : Levels (oneBody J)}
  {L : Slot V n → Slot V n → ℝ}


theorem scalar_nonzero (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (hn : 0 < n) (E : Levels (oneBody J)) (L : Slot V n → Slot V n → ℝ)
    (ha : trace (sliceOp o J η g T h n) ≠ 0) :
    scalar (ticks V n) (exchangeAmp _ g (rowStep T n)) (fieldAmp Prod.snd η h (rowStep T n))
      (onGrid E T n) L (history Prod.snd (ticks V n) (emptyPacket V)) ≠ 0 := by
  rw [scalar_grid ho hj ht hn,packet_empty,mul_one]
  exact div_ne_zero ha (Thermo.positive (kinetic_trans o J hj) T).ne'

theorem mean_grid (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (hn : 0 < n) (E : Levels (oneBody J)) (η : V → ℝ) (g h : ℝ)
    (L : Slot V n → Slot V n → ℝ) (U : V → Mono) :
    mean (ticks V n) (exchangeAmp _ g (rowStep T n)) (fieldAmp Prod.snd η h (rowStep T n))
      (onGrid E T n) L (history Prod.snd (ticks V n) (emptyPacket V))
      (history Prod.snd (ticks V n) U) = approxMean o J η g T h (packet U) n := by
  rw [mean,scalar_grid ho hj ht hn,scalar_grid ho hj ht hn,packet_empty,mul_one,approxMean,
    div_div_div_cancel_right₀ (Thermo.positive (kinetic_trans o J hj) T).ne']

omit [Fintype V] in
theorem null_field (X : Type) (π : X → V) (η : V → ℝ) (dt : ℝ) :
    fieldAmp π η 0 dt = 0 := by ext;simp [fieldAmp]

theorem exchange_small (X : Type) (hg : 0 < g) (hd : 0 < dt) (x : X) (a : Dir) :
    |exchangeAmp X g dt x a| ≤ dt*g := by
  rw [exchangeAmp,abs_mul,cross_abs,mul_one,abs_div,abs_neg,abs_of_pos (mul_pos hd hg),
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith [mul_pos hd hg]

omit [Fintype V] in
theorem field_small {X : Type} (π : X → V) (hη : ∀ i, |η i| ≤ 1)
    (hh : 0 < h) (hd : 0 < dt) (x : X) : |fieldAmp π η h dt x| ≤ dt*h := by
  rw [fieldAmp,abs_div,abs_mul,abs_of_pos (mul_pos hd hh),abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_left (hη (π x)) (mul_pos hd hh).le,mul_pos hd hh]

end Gas

end Kondo
