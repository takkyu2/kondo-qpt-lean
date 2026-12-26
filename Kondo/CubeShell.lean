module

public import Kondo.CubeBin
public import Kondo.RadialSum

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

variable {m : ℕ}

def shell (k : CubeFreq m) := max (bin k.1) (max (bin k.2.1) (bin k.2.2))

theorem shell_sum (m : ℕ) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (∑ k : CubeFreq m, f (shell k)) ≤ 64 * radial (m+2) f := by
  have h1 (i j : ℕ) := bin_sum m (fun k => f (max i (max j k))) (fun _ => hf _)
  have h2 (i : ℕ) :
      (∑ j : Period m, ∑ k : Period m, f (max i (max (bin j) (bin k)))) ≤
        4 * (4 * ∑ j ∈ range (m+2), ∑ k ∈ range (m+2), f (max i (max j k))) := by
    refine (sum_le_sum fun j _ => h1 i (bin j)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (bin_sum m (fun j => ∑ k ∈ range (m+2), f (max i (max j k)))
        (fun _ => sum_nonneg fun _ _ => hf _)) (by norm_num)
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,shell]
  refine (sum_le_sum fun i _ => h2 (bin i)).trans ?_
  simp only [← Finset.mul_sum]
  have h3 := bin_sum m (fun i => ∑ j ∈ range (m+2), ∑ k ∈ range (m+2), f (max i (max j k)))
    (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf _)
  unfold radial
  linarith only [h3]

theorem shell_energy (k : CubeFreq m) :
    4 * (2*(shell k:ℝ)+1) ≤ (↑(4*m+6):ℝ)*cubeE k := by
  have he (a : Axis) := (bin_rad (freq k a)).trans
    (mul_le_mul_of_nonneg_left (rad_le k a) (by positivity))
  have hh : ∃ a, shell k = bin (freq k a) := by
    unfold shell
    rcases max_choice (bin k.1) (max (bin k.2.1) (bin k.2.2)) with h|h
    · exact ⟨0,h⟩
    rcases max_choice (bin k.2.1) (bin k.2.2) with h'|h'
    · exact ⟨1,h.trans h'⟩
    · exact ⟨2,h.trans h'⟩
  obtain ⟨a,ha⟩ := hh
  rw [ha]
  exact he a

theorem cubeE_pos (k : CubeFreq m) : 0 < cubeE k := by
  have hp := (show 0 < 4 * (2*(shell k:ℝ)+1) by positivity).trans_le (shell_energy k)
  exact pos_of_mul_pos_right hp (by positivity)

end DOS

end Kondo
