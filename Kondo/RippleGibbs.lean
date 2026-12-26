module

public import Kondo.RippleDelta
public import Kondo.QuartGibbs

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
variable {η η₀ : V → ℝ} {g u h dt σ δ : ℝ} {n : ℕ} {E : Levels (oneBody J)}
  {L : Slot V n → Slot V n → ℝ}

theorem Calm.finite (d : Calm g u T σ δ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hbip : bipartite J η₀) (ht : 0 < T) (hn : 0 < n)
    (p : Split Prod.snd (onGrid E T n) 8192 σ (rowStep T n) (1/T))
    (hη : ∀ j, |η j| ≤ 1) (hh : 0 < h) (hhg : h ≤ δ*T/128)
    (ha : trace (sliceOp o J η g u T h n) ≠ 0)
    (hz : trace (sliceOp o J η g u T 0 n) ≠ 0) (i : V) :
    |approxMean o J η g u T h (packet (probe i)) n -
      approxMean o J η g u T 0 (packet (probe i)) n| ≤ 512*h/T := by
  obtain ⟨L,p,N,inst,⟨A⟩⟩ := p
  have h₀ := scalar_nonzero ho hj ht hn E L hz
  rw [null_field] at h₀
  have hd := step_pos ht hn
  have hb := d.delta hd
    p (half_grid hbip E T) (small_exchange _ d.pos hd) hh hhg
    (field_small _ hη hh hd) (standard_good _ (tick_surface V n))
    (standard_one _ _) (liftSpin A) (Noise.table E ht hn) (tick_surface V n)
    (scalar_nonzero ho hj ht hn E L ha) h₀ (probe_good _ _ i) (probe_charged _ (tick_surface V n) i)
  rw [← null_field _ Prod.snd η (rowStep T n),mean_grid ho hj ht hn,mean_grid ho hj ht hn] at hb
  exact hb

theorem Calm.at_site (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hbip : bipartite J η₀) (d : Calm g u T σ δ) (ht : 0 < T)
    (p : FreeBound J 8192 σ T) (hη : ∀ j, |η j| ≤ 1)
    (hh : 0 < h) (hhg : h ≤ δ*T/128) (i : V) :
    |gibbs (H o J g u - h • M η) T false (atSite i locZ) -
      gibbs (H o J g u - (0:ℝ) • M η) T false (atSite i locZ)| ≤ 256*h/T := by
  obtain ⟨E,pe⟩ := p
  have hl := ((mean_limit o hj η g u T h (packet (probe i))).sub
    (mean_limit o hj η g u T 0 (packet (probe i)))).abs
  have he := le_of_tendsto hl (b := 512*h/T) (by
    filter_upwards [eventually_gt_atTop 0,pe,partition_eventually o hj η g u T h,
      partition_eventually o hj η g u T 0] with n hn pn ha hz
    exact d.finite ho hj hbip ht hn pn hη hh hhg ha hz i)
  rw [probe_packet,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  rw [show 512*h/T = 2*(256*h/T) by ring] at he
  exact le_of_mul_le_mul_left he (by norm_num)

theorem Calm.total (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hbip : bipartite J η₀) (d : Calm g u T σ δ) (ht : 0 < T)
    (p : FreeBound J 8192 σ T) (hη : ∀ j, |η j| ≤ 1) (hh : 0 < h) (hhg : h ≤ δ*T/128) :
    gibbs (H o J g u - h • M η) T false (M η) -
      gibbs (H o J g u - (0:ℝ) • M η) T false (M η) ≤
      (Fintype.card V:ℝ) * (256*h/T) := by
  let ω := fun s : ℝ => gibbs (H o J g u - s • M η) T false
  change ω h (M η) - ω 0 (M η) ≤ _
  rw [M,map_sum,map_sum,← sum_sub_distrib]
  refine (sum_le_sum (g := fun _ => 256*h/T) fun i _ => ?_).trans_eq (by simp)
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hη i)).trans
    (Calm.at_site ho hj hbip d ht p hη hh hhg i)

end Gas.Hub

end Kondo
