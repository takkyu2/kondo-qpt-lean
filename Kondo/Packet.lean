module

public import Kondo.AmpLeg

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {T b d m : ℝ}

def packet (o : V → ℕ) (t : Bool) (p : V → ℝ) := ∑ i, p i • c o i t

theorem packet_cross (ho : Function.Injective o) (t : Bool) (p : V → ℝ) (j : V)
    (s : Bool) :
    anti (packet o t p)ᵀ (c o j s) =
      if s = t then p j • (1 : Op V) else 0 := by
  rw [anti,add_comm]
  simp only [packet,transpose_sum,transpose_smul,
    Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc,← sum_add_distrib,
    ← smul_add,car_mixed o ho]
  by_cases hs : s = t <;> simp [hs]

theorem packet_gram (ho : Function.Injective o) (t : Bool) (p : V → ℝ) :
    anti (packet o t p)ᵀ (packet o t p) = size p ^ 2 • (1 : Op V) := by
  have h (X : Op V) : anti Xᵀ (packet o t p) = ∑ j, p j • anti Xᵀ (c o j t) := by
    simp only [anti,packet,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,
      smul_mul_assoc,smul_add,sum_add_distrib]
  rw [h,size_sq]
  simp only [packet_cross ho,↓reduceIte,smul_smul,← sum_smul,sq]

theorem packet_comm {B : Op V} (t : Bool) (p : V → ℝ)
    (hc : ∀ i, B * c o i t = c o i t * B) :
    B * packet o t p = packet o t p * B := by
  simp only [packet,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,hc]

theorem pair_budget (B D : Op V) (hz : B * Bᵀ + Bᵀ * B = 1)
    (hl : B * D = D * B) (hr : Bᵀ * D = D * Bᵀ) :
    anti (Bᵀ * D)ᵀ (Bᵀ * D) + anti (B * D)ᵀ (B * D) = anti Dᵀ D := by
  rw [anti,anti,anti,add_add_add_comm]
  congr 1
  · rw [transpose_mul,transpose_mul,transpose_transpose,mul_assoc,mul_assoc Dᵀ Bᵀ,
      ← mul_add,← mul_assoc,← mul_assoc Bᵀ B,← add_mul,hz,one_mul]
  rw [hl,hr,transpose_mul,transpose_mul,transpose_transpose,← mul_assoc,
    ← mul_assoc (D * B) Bᵀ,← add_mul,mul_assoc,mul_assoc D B Bᵀ,← mul_add,
    add_comm (Bᵀ * B),hz,mul_one]

end Kondo
