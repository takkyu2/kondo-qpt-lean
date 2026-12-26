module

public import Kondo.BandOff

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

namespace Slab

variable {r q z : ℝ} {s n : ℕ} {X : Op V} {S : Finset V}

variable {ω : Op V →ₗ[ℝ] ℝ} {C : ℝ}

theorem small_fee (hc : 0 ≤ C) (hg : 0 < g) (ha : 0 ≤ a) (hx : a ≤ 1/256) :
    mixFee a 13 6 g 0 (C*g) ≤ (45/4+12*C)*g*a^2 := by
  have hv : 9/10 ≤ (1-a*13)^2 := by nlinarith [sq_nonneg a]
  have hw : 1/(1-a*13)^2 - 1 ≤ 30*a := by
    rw [sub_le_iff_le_add,div_le_iff₀ (by linarith : 0 < (1-a*13)^2)]
    nlinarith [mul_le_mul_of_nonneg_left hv ha,sq_nonneg a]
  have ht : (a*(6/2))^2 / (1-a*(6/2)) ≤ 12*a^2 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-a*(6/2))]
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg a)]
  unfold mixFee tailFee
  have h1 := mul_le_mul_of_nonneg_left hw (show 0 ≤ a*(3*g/4+0/2) by positivity)
  have h2 := mul_le_mul_of_nonneg_left ht (show 0 ≤ C*g by positivity)
  linarith only [h1,h2]

theorem close_mixed (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) (hw : ∀ i, ∑ j, |J i j| ≤ 6)
    (hg : 0 < g) (hg' : g ≤ 1) (ha : 0 ≤ a) (hx : a ≤ 1/256)
    (hc : 0 ≤ C) (hs : MixedControl ω o (C*g)) (i j : V) :
    |ω (slab (H o J g 0) o a i * atSite j locZ) -
      (crossed ω i j + (a*g/8)*zz ω i j)| ≤ (45/4+12*C)*g*a^2 := by
  have hh := mixed_slope ho hj hd (by norm_num : (0:ℝ) ≤ 6) hw hg le_rfl
    (by linarith : 2*6 + (3*g/4+0/2) ≤ 13) ha (by linarith) hs.1 j
    (by positivity : 0 ≤ C*g) (hs.2.1 j) (hs.2.2 j) i
  simpa only [mul_zero,zero_div,sub_zero,one_mul] using hh.trans (small_fee hc hg ha hx)

theorem diff_mixed (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) (hw : ∀ i, ∑ j, |J i j| ≤ 6)
    (hg : 0 < g) (hg' : g ≤ 1) (ha : 0 < a) (hx : a ≤ 1/512)
    (hc : 0 ≤ C) (hs : MixedControl ω o (C*g)) (i j : V) :
    |ω (shortSpin (H o J g 0) o g 0 a i * atSite j locZ) - zz ω i j| ≤ (450+480*C)*a := by
  have h1 := close_mixed ho hj hd hw hg hg' ha.le (by linarith) hc hs i j
  have h2 := close_mixed ho hj hd hw hg hg'
    (by positivity : 0 ≤ 2*a) (by linarith) hc hs i j
  have h3 := (abs_sub _ _).trans (add_le_add h2 h1)
  simp only [shortSpin,Nat.cast_ofNat,mul_zero,zero_div,zero_smul,add_zero,smul_mul_assoc,
    sub_mul,map_smul,map_sub,smul_eq_mul]
  rw [div_mul_eq_mul_div,div_sub' (by positivity : a*g ≠ 0),abs_div,
    abs_of_pos (by positivity : 0 < a*g),div_le_iff₀ (by positivity : 0 < a*g)]
  rw [abs_le] at h3 ⊢
  constructor <;> linarith only [h3]

end Slab

end Kondo
