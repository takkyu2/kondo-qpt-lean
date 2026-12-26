module

public import Kondo.QuartGrid

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ}
variable {η : V → ℝ} {g u h dt σ τ : ℝ} {n : ℕ} {E : Levels (oneBody J)}
  {L : Slot V n → Slot V n → ℝ}

theorem small_exchange (X : Type) (hg : 0 < g) (hd : 0 < dt) (x : X) (a : Dir) :
    |exchangeAmp X g dt x a| ≤ dt*g/4 := by
  rw [exchangeAmp,abs_mul,cross_abs,mul_one,abs_div,abs_neg,abs_of_pos (mul_pos hd hg),
    abs_of_pos (by norm_num : (0:ℝ)<4)]

theorem Screen.estimate_grid (d : Screen g u σ τ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hbip : bipartite J η) (ht : 0 < T) (hn : 0 < n) (k : τ ≤ T)
    (p : Split Prod.snd (onGrid E T n) 8192 σ (rowStep T n) (1/T))
    (hη : ∀ j, |η j| ≤ 1) (hh : 0 < h) (hhg : h ≤ g^3)
    (ha : trace (sliceOp o J η g u T h n) ≠ 0)
    (hz : trace (sliceOp o J η g u T 0 n) ≠ 0) (i : V) :
    |approxMean o J η g u T h (packet (probe i)) n -
      approxMean o J η g u T 0 (packet (probe i)) n| ≤ 4*h/g^3 := by
  obtain ⟨L,p,N,inst,⟨A⟩⟩ := p
  have h₀ := scalar_nonzero ho hj ht hn E L hz
  rw [null_field] at h₀
  have hd := step_pos ht hn
  have hb := d.difference hd (by positivity) (by rwa [← mul_div_assoc,mul_one,div_le_one ht])
    p (half_grid hbip E T) (small_exchange _ d.pos hd) hh hhg
    (field_small _ hη hh hd) (standard_good _ (tick_surface V n))
    (standard_one _ _) (liftSpin A) (Noise.table E ht hn) (tick_surface V n)
    (scalar_nonzero ho hj ht hn E L ha) h₀ (probe_good _ _ i)
  rw [← null_field _ Prod.snd η (rowStep T n),mean_grid ho hj ht hn,mean_grid ho hj ht hn,
    vol,Finset.card_singleton,pow_one] at hb
  exact hb

end Gas.Hub

end Kondo
