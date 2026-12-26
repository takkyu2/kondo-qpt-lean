module

public import Kondo.HotBoost
public import Kondo.DemandDiag

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Hot

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X Y B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m n : ℕ}
  {S R : Finset V} {i j : V}

theorem Region.initial (l : Region o J η g u T h) :
    Bound o (effect o J η g u T h) (h+2) := by
  have hh := l.pos
  refine ⟨by positivity,fun S X a _ ha => ?_⟩
  have h0 := ha.1
  rw [effect,gap,LinearMap.sub_apply]
  apply ((abs_sub _ _).trans (add_le_add (ha.mean l.state) (ha.mean l.state0))).trans
  have hv : (1:ℝ) ≤ 2^S.card := one_le_pow₀ (by norm_num)
  exact le_trans (by linarith [mul_nonneg hh h0] : a+a ≤ (h+2)*1*a)
    (by gcongr)

theorem Region.decay (l : Region o J η g u T h) : Bound o (effect o J η g u T h) h := by
  have hd (n : ℕ) : Bound o (effect o J η g u T h) (h+2*(4/5)^n) := by
    induction n with
    | zero => simpa only [pow_zero,mul_one] using l.initial
    | succ n ih =>
      rw [pow_succ,show h+2*((4/5:ℝ)^n*(4/5)) = (h+2*(4/5)^n)*(4/5)+h/5 by ring]
      exact l.boost ih
  have hl : Tendsto (fun n : ℕ => h+2*(4/5:ℝ)^n) atTop (𝓝 h) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)).const_mul 2 |>.const_add h
  exact ⟨l.pos,fun S X a hx ha => ge_of_tendsto ((hl.mul_const _).mul_const _)
    (Eventually.of_forall fun n => (hd n).2 _ _ _ hx ha)⟩

theorem Region.response (l : Region o J η g u T h) :
    |gibbs (H o J g u - h • M η) T false (M η)| ≤ Fintype.card V * h := by
  have hz := OrderingField.iso_zero (thermal_rotation o J g u T false) η
  have he : effect o J η g u T h (M η) = gibbs (H o J g u - h • M η) T false (M η) := by
    rw [effect,gap,LinearMap.sub_apply,hz,sub_zero,bias,neg_smul,sub_eq_add_neg]
  rw [← he,M,map_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_card_nsmul _ _ h (fun i _ => ?_)).trans_eq (by rw [card_univ,nsmul_eq_mul])
  have hh := l.decay.2 {i} _ _ ((Inside.site l.inj z_even (mem_singleton_self i)).smul
    (η i)) ((cap_z i).scale (η i))
  have ha : |η i| = 1 := by nlinarith [l.color i,abs_nonneg (η i),sq_abs (η i)]
  exact hh.trans_eq (by rw [ha,card_singleton]; ring)

end Hot

end Kondo
