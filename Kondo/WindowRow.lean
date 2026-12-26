module

public import Kondo.WindowSelect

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

theorem stable_low (h : Size m d) (ha : a ≤ 1/1400) :
    Cold.Stable (@basis m) (low screen d a) := by
  have hd : a/8 ≤ kernel m d 0 := by linarith only [ha,h.diagonal.1]
  have hs : 0 < strength m d a := by
    unfold strength
    linarith only [h.mass.1,ha]
  obtain ⟨w,hw,he⟩ := L_prob h.pos hd hs
  have hh : Cold.Stable (@basis m) (L d a) := he.symm ▸ hw.stable
  exact Cold.Stable.mul (near_eigen m) (walk_stable m Cubic.length)
    (Cold.Stable.pow (near_eigen m) hh 2)

theorem row (h : Size m d) (ha : a ≤ 1/1400) (i : Cube m) :
    ∑ j, |Interpolate.coeff basis (multiplier d a) i j| ≤ 100 := by
  let F (w : Cube m → ℝ) := Interpolate.coeff basis w i
  have h₁ : ∑ j, |F (fun _ => 1) j| ≤ 1 := Cold.Stable.one (near_eigen m) i
  have h₂ : ∑ j, |F (p d) j| ≤ 1 := (P_ok h).stable i
  have h₃ : ∑ j, |F (low screen d a) j| ≤ 1 := stable_low h ha i
  have he (j : Cube m) : F (multiplier d a) j =
      off m d*stepSize * (F (fun _ => 1) j + 2.1*F (p d) j - 3.1*F (low screen d a) j) := by
    simp only [F,Interpolate.coeff,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    unfold multiplier target
    ring
  have hp := off_pos h
  have hs := step_pos
  have hv (j : Cube m) : |F (multiplier d a) j| ≤ off m d*stepSize *
      (|F (fun _ => 1) j| + 2.1*|F (p d) j| + 3.1*|F (low screen d a) j|) := by
    rw [he,abs_mul,abs_of_pos (mul_pos hp hs)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2.1),
      abs_of_pos (by norm_num : (0:ℝ) < 3.1)]
  apply (sum_le_sum fun j _ => hv j).trans
  rw [← Finset.mul_sum,sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (show _ ≤ (6.2:ℝ) by linarith only [h₁,h₂,h₃])
    (by positivity : 0 ≤ off m d*stepSize)).trans
  unfold stepSize
  linarith only [h.off.2]

end Window

end Kondo
