module

public import Kondo.QuartEstimate
public import Kondo.TableGibbs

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

theorem partition_eventually (o : V → ℕ) (hj : ∀ i j, J i j = J j i)
    (η : V → ℝ) (g u T h : ℝ) : ∀ᶠ n in atTop, trace (sliceOp o J η g u T h n) ≠ 0 :=
  (part_limit o J η g u T h).eventually_ne (heat_pos o hj η g u T h).ne'

theorem local_response (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hbip : bipartite J η) (d : Screen g u σ τ) (ht : 0 < T) (hc : τ ≤ T)
    (p : FreeBound J 8192 σ T) (hη : ∀ j, |η j| ≤ 1)
    (hh : 0 < h) (hhg : h ≤ g^3) (i : V) :
    |gibbs (H o J g u - h • M η) T false (atSite i locZ) -
      gibbs (H o J g u - (0:ℝ) • M η) T false (atSite i locZ)| ≤ 2*h/g^3 := by
  obtain ⟨E,pe⟩ := p
  have hl := ((mean_limit o hj η g u T h (packet (probe i))).sub
    (mean_limit o hj η g u T 0 (packet (probe i)))).abs
  have he := le_of_tendsto hl (b := 4*h/g^3) (by
    filter_upwards [eventually_gt_atTop 0,pe,partition_eventually o hj η g u T h,
      partition_eventually o hj η g u T 0] with n hn pn ha hz
    exact d.estimate_grid ho hj hbip ht hn hc pn hη hh hhg ha hz i)
  rw [probe_packet,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  rw [show 4*h/g^3 = 2*(2*h/g^3) by ring] at he
  exact le_of_mul_le_mul_left he (by norm_num)

theorem total_response (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hbip : bipartite J η) (d : Screen g u σ τ) (ht : 0 < T) (hc : τ ≤ T)
    (p : FreeBound J 8192 σ T) (hη : ∀ j, |η j| ≤ 1) (hh : 0 < h) (hhg : h ≤ g^3) :
    gibbs (H o J g u - h • M η) T false (M η) -
      gibbs (H o J g u - (0:ℝ) • M η) T false (M η) ≤
      (Fintype.card V:ℝ) * (2*h/g^3) := by
  let ω := fun s : ℝ => gibbs (H o J g u - s • M η) T false
  change ω h (M η) - ω 0 (M η) ≤ _
  rw [M,map_sum,map_sum,← sum_sub_distrib]
  refine (sum_le_sum (g := fun _ => 2*h/g^3) fun i _ => ?_).trans_eq (by simp)
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hη i)).trans
    (local_response ho hj hbip d ht hc p hη hh hhg i)

end Gas.Hub

end Kondo
