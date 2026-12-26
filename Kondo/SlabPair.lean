module

public import Kondo.LegCap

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

/-- The factor (-1)^n comes from evolving two annihilation operators
backwards and then taking the transpose of the first leg. -/
def pair (n : ℕ) (X Y : Op V) : Op V :=
  ((-1:ℝ)^n) • (Xᵀ * Y) - X * Yᵀ

def pairAt (A : Op V) (o : V → ℕ) (i : V) (t : Bool) (n k : ℕ) :=
  pair n (leg A o i t k) (leg A o i t (n-k))

def piece (A : Op V) (o : V → ℕ) (i : V) (n k : ℕ) : Op V :=
  (1/4:ℝ) • (pairAt A o i false n k - pairAt A o i true n k)

def term (A : Op V) (o : V → ℕ) (i : V) (n : ℕ) :=
  ∑ k ∈ range (n+1), piece A o i n k

theorem pair_tr (n : ℕ) (X Y : Op V) : (pair n X Y)ᵀ = pair n Y X := by simp [pair]

theorem term_tr (A : Op V) (o : V → ℕ) (i : V) (n : ℕ) :
    (term A o i n)ᵀ = term A o i n := by
  rw [term,Matrix.transpose_sum]
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl ?_
  intro k hk
  have h : n-(n-k) = k := by have := mem_range.mp hk; omega
  simp only [piece,pairAt,transpose_smul,transpose_sub,pair_tr,Nat.add_sub_cancel,h]

theorem pair_cap (n : ℕ) (ha : Cap A a) (hb : Cap B b) :
    Cap (pair n A B) (2*a*b) :=
  (((ha.tr.mul hb).scale ((-1:ℝ)^n)).sub (ha.mul hb.tr)).mono (by
    rw [abs_pow,abs_neg,abs_one,one_pow]
    exact le_of_eq (by ring))

theorem pair_diff {C D : Op V} (n : ℕ) (ha : Cap A a) (hd : Cap D b)
    (hx : Cap (A-C) r) (hy : Cap (B-D) q) :
    Cap (pair n A B - pair n C D) (2*a*q + 2*r*b) := by
  have he : pair n A B - pair n C D = pair n A (B-D) + pair n (A-C) D := by
    simp only [pair,transpose_sub,mul_sub,sub_mul,smul_sub]
    abel
  rw [he]
  exact (pair_cap n ha hy).add (pair_cap n hx hd)

theorem term_sum {f : Bool → ℕ → Op V}
    (hf : ∀ t k, k ≤ n → Cap (f t k) (2*a*weight r k*weight r (n-k)))
    (ha : 0 ≤ a) (hr : 0 ≤ r) :
    Cap (∑ k ∈ range (n+1), (1/4:ℝ) • (f false k - f true k)) (a*r^n) := by
  have hk (k : ℕ) (h : k ∈ range (n+1)) :
      Cap ((1/4:ℝ) • (f false k - f true k)) (a*r^n/(n+1)) := by
    have hd : k ≤ n := Nat.le_of_lt_succ (mem_range.mp h)
    refine (((hf false k hd).sub (hf true k hd)).scale _).mono ?_
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
    calc
      _ = a*r^n / ((k+1)*((n-k:ℕ)+1)) := by
        rw [weight,weight]
        have he : r^n = r^k * r^(n-k) := by rw [← pow_add,Nat.add_sub_of_le hd]
        rw [he]
        field_simp
        ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have he : (k:ℝ) + (↑(n-k):ℝ) = n := by exact_mod_cast Nat.add_sub_of_le hd
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
          (Nat.cast_nonneg (α := ℝ) (n-k))]
  refine (Cap.sum _ hk).mono ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    mul_div_cancel₀ _ (by positivity)]

end Slab

end Kondo
