module

public import Kondo.CubeShell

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

theorem cube_pole (k : CubeFreq m) :
    1 / cubeE k ^ 2 ≤ ((↑(4*m+6):ℝ)^2 / 16) * (1/(2*(shell k:ℝ)+1)^2) := by
  have he := pow_le_pow_left₀ (by positivity) (shell_energy k) 2
  have hp := cubeE_pos k
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [he]

theorem cube_inverse (m : ℕ) :
    avg (fun k : CubeFreq m => 1 / cubeE k^2) ≤ 4/3 := by
  refine (avg_mono cube_pole).trans ?_
  rw [avg,div_le_iff₀ (by positivity),← Finset.mul_sum]
  have hs := (shell_sum m (fun j => 1/(2*(j:ℝ)+1)^2) (fun _ => by positivity)).trans
    (mul_le_mul_of_nonneg_left (radial_inverse _) (by norm_num))
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (↑(4*m+6):ℝ)^2/16)).trans
  simp only [CubeFreq,Period,Fintype.card_prod,ZMod.card,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul]
  have h : 4*((m:ℝ)+2) ≤ 4/3*(4*m+6) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (4*(m:ℝ)+6))]

theorem cube_q (x : Cube m) (hs : 0 < s) : qSq (cubeJ m) x s ≤ 4/3 := by
  rw [(cube_modes x).q cube_symm hs]
  refine le_trans (avg_mono ?_) (cube_inverse m)
  intro k
  rw [← one_div]
  exact one_div_le_one_div_of_le (pow_pos (cubeE_pos k) _) (le_add_of_nonneg_left (sq_nonneg _))

theorem avg_young [Nonempty D] {f : D → ℝ} (hf : ∀ k, 0 < f k)
    (hs : avg (fun k => 1 / f k^2) ≤ P) (g : ℝ) :
    avg (fun k => weak g (f k)) ≤ (1+P)/2 := by
  have h (k : D) : weak g (f k) ≤ (1+1 / f k^2)/2 := by
    refine (one_div_le_one_div_of_le (hf k) (le_max_right g (f k))).trans ?_
    have hp := hf k
    field_simp
    nlinarith [sq_nonneg (f k - 1)]
  refine (avg_mono h).trans ?_
  have hc : (0:ℝ) < Fintype.card D := by positivity
  rw [avg,div_le_iff₀ hc,← Finset.sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ]
  rw [avg,div_le_iff₀ hc] at hs
  linarith only [hs]

theorem cube_free_size (m : ℕ) (hg : 0 < g) :
    FreeSize (cubeJ m) g (7/6) := by
  have hf := avg_young cubeE_pos (cube_inverse m) g
  exact fun i => (cube_modes i).bound cube_symm hg (hf.trans_eq (by norm_num))

end DOS

end Kondo
