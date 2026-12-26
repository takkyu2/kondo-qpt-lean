module

public import Kondo.TableNeutral
public import Kondo.TableAtom

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ}

theorem rotate_trace (ha : Aᵀ = A) (ht : 0 < T) (hc : Commute B A) (Y : Op V) :
    gibbs A T false (Y * B) = gibbs A T false (B * Y) := by
  have h : Wick.Line A B 0 := by rw [Wick.Line,comm,hc.eq,sub_self,zero_smul]
  have he := h.trace_right ha ht Y
  have hf : fermi T 0 = 1/2 := by simp [fermi,ht.ne'];norm_num
  rw [hf,anti,map_add] at he
  linarith

theorem vanish (ha : Aᵀ = A) (ht : 0 < T) (hc : Commute B A) (hb : B * B = 1)
    (Y : Op V) (hy : B*Y = -(Y*B)) : gibbs A T false Y = 0 := by
  have h := rotate_trace ha ht hc (Y*B)
  rw [mul_assoc,hb,mul_one,← mul_assoc B,hy,neg_mul,mul_assoc,hb,mul_one,map_neg] at h
  linarith

theorem separate (hj : ∀ i j, J i j = J j i) (ht : 0 < T) (U : V → Mono) (h : neutral B) :
    gibbs (kinetic o J) T false (B * packet U) =
      packetTrace U * gibbs (kinetic o J) T false B := by
  by_cases he : ∀ i, (U i).tag = 0
  · rw [packet_zero U he,mul_smul_comm,mul_one,map_smul,smul_eq_mul]
  push Not at he
  obtain ⟨i,hi⟩ := he
  have hh : packetTrace U = 0 :=
    prod_eq_zero (mem_univ i) (by simp [Mono.tr,hi])
  obtain ⟨p,hp,ha⟩ := packet_anti U i hi
  rw [hh,zero_mul]
  apply vanish (kinetic_trans o J hj) ht (neutral_kinetic o J i p) hp
  rw [← mul_assoc,(h i p).eq,mul_assoc,ha,mul_neg,mul_assoc]

end Gas

end Kondo
