module

public import Kondo.HopCost

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

namespace Slab

variable {r q z : ℝ} {s n : ℕ} {X : Op V} {S : Finset V}

def act (A : Op V) : Op V →ₗ[ℝ] Op V where
  toFun X := comm A X
  map_add' := comm_addR A
  map_smul' t X := comm_smulR A X t

def nest (A : Op V) (n : ℕ) : Op V →ₗ[ℝ] Op V :=
  Nat.rec (motive := fun _ => Op V →ₗ[ℝ] Op V) LinearMap.id
    (fun _ F => F.comp (act A)) n

theorem nest_succ (A : Op V) (n : ℕ) (X : Op V) :
    nest A (n+1) X = nest A n (comm A X) := rfl

theorem nest_outer (A : Op V) (n : ℕ) (X : Op V) :
    nest A (n+1) X = comm A (nest A n X) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => exact ih (comm A X)

def rise (r : ℝ) (s n : ℕ) := (s.ascFactorial n : ℝ) * (2*r)^n

theorem rise_nn (hr : 0 ≤ r) (s n : ℕ) : 0 ≤ rise r s n := by
  unfold rise
  positivity

theorem rise_step (r : ℝ) (s n : ℕ) :
    rise r s (n+1) = rise r (s+1) n * (2*r*s) := by
  have h (n : ℕ) : s.ascFactorial (n+1) = (s+1).ascFactorial n * s := by
    induction n with
    | zero => simp [Nat.ascFactorial]
    | succ n ih =>
      rw [Nat.ascFactorial_succ,ih,Nat.ascFactorial_succ]
      ring
  rw [rise,rise,h,Nat.cast_mul,pow_succ]
  ring

theorem nested (ha : LocalCost o A r) (hx : Confined o S X) (hc : Cap X a)
    (hs : S.card ≤ s) (n : ℕ) :
    Cap (nest A n X) (rise r s n * a) := by
  induction n generalizing S X a s with
  | zero => simpa [rise,nest] using hc
  | succ n ih =>
    have hh := ha.2 S X a hx hc (nest A n) _ (rise_nn ha.1 (s+1) n)
      fun R Y w hd hy hw => ih hy hw (by omega)
    rw [nest_succ,rise_step,mul_assoc (rise _ _ _) (2*r*s)]
    exact hh.mono (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (by have := ha.1; positivity)) hc.1)
      (rise_nn ha.1 _ _))

end Slab

end Kondo
