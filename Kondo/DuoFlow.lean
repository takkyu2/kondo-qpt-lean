module

public import Kondo.DuoBits

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq I] {o : T → ℕ}
    {A : Matrix I I ℝ} {C : T → Matrix I I ℝ} {t : ℝ} {i j : T}

def singletonFlow (A : Matrix I I ℝ) (C : T → Matrix I I ℝ)
    (o : T → ℕ) (t : ℝ) (i : T) := strip o A C t (singleBit i)

def doubleFlow (A : Matrix I I ℝ) (C : T → Matrix I I ℝ)
    (o : T → ℕ) (t : ℝ) (i j : T) (s : ℝ) :=
  if i=j then 0 else before o i (twoBit i j) • strip o A C t (twoBit i j) s

theorem flow_one (A : Matrix I I ℝ) (C : T → Matrix I I ℝ) (o : T → ℕ) (t : ℝ) (i : T) :
    singletonFlow A C o t i 1 = 0 :=
  strip_final o A C t _ (fun he => by have h := congrFun he i; simp [singleBit,down] at h)

theorem flow_two (A : Matrix I I ℝ) (C : T → Matrix I I ℝ) (o : T → ℕ) (t : ℝ) (i j : T) :
    doubleFlow A C o t i j 1 = 0 := by
  rw [doubleFlow]
  split
  · rfl
  rename_i h
  rw [strip_final o A C t _ (two_live h),smul_zero]

theorem flow_deriv (ho : Function.Injective o) (A : Matrix I I ℝ) (C : T → Matrix I I ℝ)
    (t : ℝ) (i j : T) (s : ℝ) :
    HasDerivAt (doubleFlow A C o t i j)
      ((-t) • (moving A C t i s * singletonFlow A C o t j s -
        moving A C t j s * singletonFlow A C o t i s)) s := by
  by_cases h : i=j
  · subst j
    unfold doubleFlow
    simpa using! hasDerivAt_const s (0 : Matrix I I ℝ)
  have hh := (moving_deriv (row_two ho h A C)
    (B := port I (down T) * exp ((-t) • A)) t s).const_smul (before o i (twoBit i j))
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_assoc (C i),Matrix.mul_assoc (C j),turn_slice A (C i),turn_slice A (C j)] at hh
  rw [smul_comm _ (-t),smul_smul (before _ _ _),before_sq,one_smul] at hh
  unfold doubleFlow
  simpa only [ite_eq_right h,singletonFlow,moving,strip,Pi.smul_def] using! hh

theorem excess_deriv (ho : Function.Injective o) (A : Matrix I I ℝ) (C : T → Matrix I I ℝ)
    (t : ℝ) (i j : T) (s : ℝ) :
    HasDerivAt (fun y : ℝ => doubleFlow A C o t i j y -
        singletonFlow A C o t i y * singletonFlow A C o t j y)
      (t • anti (moving A C t j s) (singletonFlow A C o t i s)) s := by
  have h1 (k : T) : HasDerivAt (singletonFlow A C o t k) ((-t) • moving A C t k s) s :=
    strip_first o A C t k s
  convert! (flow_deriv ho A C t i j s).sub ((h1 i).mul (h1 j)) using 1
  simp only [anti,smul_add,smul_sub,smul_mul_assoc,mul_smul_comm,neg_smul,mul_neg,neg_mul]
  abel

end Pulse

end Kondo
