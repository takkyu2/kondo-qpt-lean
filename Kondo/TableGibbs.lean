module

public import Kondo.TableEstimate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {B σ : ℝ} {T : ℝ}
variable {η : V → ℝ} {g h dt : ℝ} {n : ℕ} {E : Levels (oneBody J)}
  {L : Slot V n → Slot V n → ℝ}


/-- At fixed volume the required tail of the mesh can depend on every parameter. -/
def FreeBound (J : V → V → ℝ) (B σ T : ℝ) : Prop :=
  ∃ E : Levels (oneBody J), ∀ᶠ n in atTop,
    Split Prod.snd (onGrid E T n) B σ (rowStep T n) (1/T)

theorem partition_eventually (o : V → ℕ) (hj : ∀ i j, J i j = J j i)
    (η : V → ℝ) (g T h : ℝ) : ∀ᶠ n in atTop, trace (sliceOp o J η g T h n) ≠ 0 :=
  (part_limit o J η g T h).eventually_ne (heat_pos o hj η g T h).ne'

theorem local_response (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hg : 0 < g) (hg' : g ≤ 1) (hB : 1 ≤ B) (ht : 0 < T) (hc : ceiling B*g^2 ≤ T)
    (p : FreeBound J B (band B g) T) (hη : ∀ j, |η j| ≤ 1)
    (hh : 0 < h) (hhg : h ≤ g^3) (i : V) :
    |gibbs (H o J g 0 - h • M η) T false (atSite i locZ) -
      gibbs (H o J g 0 - (0:ℝ) • M η) T false (atSite i locZ)| ≤ 2*h/g^3 := by
  obtain ⟨E,pe⟩ := p
  have hl := ((mean_limit o hj η g T h (packet (probe i))).sub
    (mean_limit o hj η g T 0 (packet (probe i)))).abs
  have he := le_of_tendsto hl (b := 4*h/g^3) (by
    filter_upwards [eventually_gt_atTop 0,pe,partition_eventually o hj η g T h,
      partition_eventually o hj η g T 0] with n hn pn ha hz
    have k : Range g B (rowStep T n) (1/T) :=
      ⟨hg,hg',hB,step_pos ht hn,by positivity,by rwa [← mul_div_assoc,mul_one,div_le_one ht]⟩
    exact estimate_grid ho hj ht hn k pn hη hh hhg ha hz i)
  rw [probe_packet,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  rw [show 4*h/g^3 = 2*(2*h/g^3) by ring] at he
  exact le_of_mul_le_mul_left he (by norm_num)

theorem total_response (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hg : 0 < g) (hg' : g ≤ 1) (hB : 1 ≤ B) (ht : 0 < T) (hc : ceiling B*g^2 ≤ T)
    (p : FreeBound J B (band B g) T) (hη : ∀ j, |η j| ≤ 1) (hh : 0 < h) (hhg : h ≤ g^3) :
    gibbs (H o J g 0 - h • M η) T false (M η) -
      gibbs (H o J g 0 - (0:ℝ) • M η) T false (M η) ≤
      (Fintype.card V:ℝ) * (2*h/g^3) := by
  let ω := fun s : ℝ => gibbs (H o J g 0 - s • M η) T false
  change ω h (M η) - ω 0 (M η) ≤ _
  rw [M,map_sum,map_sum,← sum_sub_distrib]
  refine (sum_le_sum (g := fun _ => 2*h/g^3) fun i _ => ?_).trans_eq (by simp)
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hη i)).trans
    (local_response ho hj hg hg' hB ht hc p hη hh hhg i)

end Gas

end Kondo
