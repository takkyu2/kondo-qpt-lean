module

public import Kondo.WindowBasic
public import Kondo.WindowPeak

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Window

open Kondo.Cubic DOS Real Routes CWalk
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ} {u w f : Cube m → ℝ}

def rem (m : ℕ) (d : ℝ) (i : Cube m) := (Routes.P m d i - 0.98792 * prob m i) / 0.01208
def r (d : ℝ) (k : Cube m) := hat (rem m d) k

theorem residue (h : Size m d) : Prob (rem m d) := by
  constructor
  · intro i
    rw [rem,rem,(P_ok h).1,(prob_ok m).1]
  constructor
  · exact fun i => div_nonneg (sub_nonneg.mpr (fraction h i)) (by norm_num)
  · have hb := (P_ok h).2.2
    have hw := (prob_ok m).2.2
    unfold Cubic.total at *
    simp only [rem,← sum_div,sum_sub_distrib,← Finset.mul_sum,hb,hw]
    norm_num

theorem decompose (d : ℝ) (k : Cube m) : p d k = 0.98792 * Grid.profile k + 0.01208 * r d k := by
  rw [Grid.profile_hat,r,p]
  simp only [hat,rem,div_mul_eq_mul_div,sub_mul,mul_assoc,← sum_div,sum_sub_distrib,← Finset.mul_sum]
  ring

theorem p_edge (h : Size m d) (i : Cube m) :
    Routes.P m d i ≤ 0.018 ∨ ∃ a, i = delta a := by
  rcases (peak (by have := h.box; omega : 8 ≤ m) i).2 with hp|hp
  · left
    have hh := sum_le_sum_of_subset_of_nonneg (s:={i}) (t:=univ) (f:=rem m d)
      (subset_univ _) (fun k _ _ => (residue h).2.1 k)
    rw [sum_singleton,show ∑ k, rem m d k = 1 from (residue h).2.2,rem,div_le_iff₀ (by norm_num)] at hh
    linarith only [hp,hh]
  exact Or.inr hp

theorem cross (h : Size m d) : τ (fun k : Cube m => r d k * Grid.profile k) ≤ 0.1362 := by
  simp only [r,Grid.profile_hat,sum_hat,coeff,(prob_ok m).1.reflect]
  have hs : ∑ i, rem m d i = 1 := (residue h).2.2
  calc
    _ ≤ ∑ i, rem m d i * 0.1362 := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (peak (by have := h.box; omega) i).1 ((residue h).2.1 _)
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

theorem profile_zero (hm : 8 ≤ m) :
    τ (fun k : Cube m => Grid.profile k) = 0 := by
  simp only [Grid.profile_hat,hat_mean (prob_ok m).1,prob_zero hm]

theorem r_one (h : Size m d) (k : Cube m) : |r d k| ≤ 1 := (residue h).bound k
theorem p_one (h : Size m d) (k : Cube m) : |p d k| ≤ 1 := (P_ok h).bound k
theorem p_lt (h : Size m d) {k : Cube m} (hk : k ≠ 0) : p d k < 1 := by
  linarith only [Q_pos hk,gap h k]

end Window

end Kondo
