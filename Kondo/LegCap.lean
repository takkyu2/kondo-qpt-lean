module

public import Kondo.NestDiff

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

theorem Cap.tr (h : Cap A a) : Cap Aᵀ a := by
  refine ⟨h.1, fun x => ?_⟩
  by_cases h0 : size (Aᵀ *ᵥ x) = 0
  · rw [h0]
    exact mul_nonneg h.1 (nonneg _)
  apply le_of_mul_le_mul_right _ ((nonneg _).lt_of_ne (Ne.symm h0))
  calc
    _ = x ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ x)) := by
      rw [← sq,← dot_sq,Matrix.dotProduct_mulVec x A,← Matrix.mulVec_transpose]
    _ ≤ _ := by
      refine (le_abs_self _).trans ((dot_le _ _).trans ?_)
      rw [mul_comm a,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.2 _) (nonneg _)

theorem cap_electron (ho : Function.Injective o) (i : V) (t : Bool) : Cap (c o i t) 1 :=
  Cap.car (by rw [car_mixed o ho]; simp)

namespace Slab

variable {r q z : ℝ} {s n : ℕ} {X : Op V} {S : Finset V}

def normFactor (n : ℕ) := ((2:ℝ)^n * (n+1).factorial)⁻¹

def leg (A : Op V) (o : V → ℕ) (i : V) (t : Bool) (n : ℕ) :=
  normFactor n • nest A n (c o i t)

def weight (r : ℝ) (n : ℕ) := r^n / (n+1)

theorem leg_norm (r : ℝ) (n : ℕ) :
    |normFactor n| * rise r 1 n = weight r n := by
  rw [normFactor,abs_of_nonneg (by positivity),rise,Nat.one_ascFactorial,
    Nat.factorial_succ,weight,mul_pow]
  push_cast
  have : 0 < (n.factorial:ℝ) := by positivity
  field_simp

theorem cap_leg (ha : LocalCost o A r) (ho : Function.Injective o)
    (i : V) (t : Bool) (n : ℕ) :
    Cap (leg A o i t n) (weight r n) := by
  have h := nested ha (Confined.field o i t) (cap_electron ho i t) (s := 1) (by simp) n
  rw [mul_one] at h
  rw [leg,← leg_norm]
  exact h.scale _

theorem cap_leg_diff (ha : LocalCost o A r) (ht : LocalCost o (A+B) r)
    (hb : LocalCost o B (r*q)) (hq : 0 ≤ q) (ho : Function.Injective o)
    (i : V) (t : Bool) (n : ℕ) :
    Cap (leg (A+B) o i t n - leg A o i t n) (n*q*weight r n) := by
  have h := nested_diff ha ht hb hq (Confined.field o i t) (cap_electron ho i t)
    (s := 1) (by simp) n
  rw [leg,leg,← smul_sub,← leg_norm]
  exact (h.scale _).mono (le_of_eq (by ring))

end Slab

end Kondo
