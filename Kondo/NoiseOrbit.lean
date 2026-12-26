module

public import Kondo.NoiseTime
public import Kondo.NoiseCarry

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick Real

variable {n : ℕ} {dt T e α : ℝ} {i j : Fin n}

def leftVec (dt T e : ℝ) (i : Fin n) : Fin n → ℝ :=
  if 0 ≤ e then fermi T (-e) • timeVec (dt*e) i else Pi.single (⟨0,lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ : Fin n) (back dt T e i)

def rightVec (dt T e : ℝ) (i : Fin n) : Fin n → ℝ :=
  if 0 ≤ e then timeVec (dt*e) i else Pi.single (⟨0,lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ : Fin n) (forth dt T e i)

theorem singleton_size (i : Fin n) (c : ℝ) : size (Pi.single i c) = |c| := by
  apply (sq_eq_sq₀ (nonneg _) (abs_nonneg _)).mp
  simp [size_sq,Pi.single_apply]

theorem left_size (hd : 0 ≤ dt) (hn : (n:ℝ)*dt = 1/T) (i : Fin n) (e : ℝ) :
    size (leftVec dt T e i) ≤ 1 := by
  by_cases h : 0 ≤ e
  · rw [leftVec,ite_eq_left h]
    have hh := time_size (mul_nonneg hd h) i
    apply le_of_sq_le_sq _ zero_le_one
    rw [← dot_sq,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,dot_sq]
    exact (mul_le_of_le_one_left (mul_nonneg (f_pos _ _) (sq_nonneg _)) (f_le _ _)).trans
      ((mul_le_of_le_one_left (sq_nonneg _) (f_le _ _)).trans (pow_le_pow_left₀ (nonneg _) hh _))
  rw [leftVec,ite_eq_right h,singleton_size]
  exact back_small (lt_of_not_ge h).le hd hn i

theorem right_size (hd : 0 ≤ dt) (T : ℝ) (i : Fin n) (e : ℝ) :
    size (rightVec dt T e i) ≤ 1 := by
  by_cases h : 0 ≤ e
  · rw [rightVec,ite_eq_left h]
    exact time_size (mul_nonneg hd h) i
  rw [rightVec,ite_eq_right h,singleton_size]
  exact forth_small (lt_of_not_ge h).le hd T i

theorem orbit (hd : 0 ≤ dt) (ht : 0 < T) (e : ℝ) (h : j.val ≤ i.val) :
    leftVec dt T e i ⬝ᵥ rightVec dt T e j =
      exp (((j.val:ℝ)*dt-i.val*dt)*e)*fermi T (-e) := by
  by_cases he : 0 ≤ e
  · rw [leftVec,rightVec,ite_eq_left he,ite_eq_left he,smul_dotProduct,
      time_dot (mul_nonneg hd he) h,smul_eq_mul,mul_comm]
    congr 2
    ring
  rw [leftVec,rightVec,ite_eq_right he,ite_eq_right he,← carry ht]
  simp

end Noise

end Kondo
