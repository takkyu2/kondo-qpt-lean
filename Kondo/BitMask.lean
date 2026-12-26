module

public import Kondo.BitStep

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {T X D : Type} [Fintype T] [Fintype X] [DecidableEq X] [Fintype D]
  {K E F L : Matrix X X ℝ} {M : Matrix X D ℝ} {A B : Matrix D D ℝ}

def mask (K : Matrix X X ℝ) (x : Bits T) : Matrix X X ℝ := if sProd x = 1 then 1 else K

theorem neg_parity {x : Bits T} (h : sProd x ≠ 1) : sProd x = -1 :=
  (sq_eq_one_iff.mp (by rw [sq,sProd_sq])).resolve_left h

omit [Fintype X] in
theorem mask_down (K : Matrix X X ℝ) : mask K (down T) = 1 := by
  simp [mask,sProd,down,sig]

theorem mask_orth (hk : K * K = 1) (ht : Kᵀ = K) (x : Bits T) :
    (mask K x)ᵀ * mask K x = 1 := by
  unfold mask
  split <;> simp [ht,hk]

theorem mask_next (hk : K * K = 1) (x : Bits T) (i : T) :
    mask K (flip i x) * K = mask K x := by
  by_cases h : sProd x = 1
  · norm_num [mask,switches_parity,h,hk]
  norm_num [mask,switches_parity,neg_parity h]

theorem mask_even (he : E*K = K*E) (x : Bits T) : E * mask K x = mask K x * E := by
  unfold mask
  split <;> simp [he]

theorem mask_odd (hf : F*K = -(K*F)) (x : Bits T) :
    F * mask K x = sProd x • (mask K x * F) := by
  by_cases h : sProd x = 1
  · simp [mask,h]
  norm_num [mask,neg_parity h,hf]

theorem mask_motion (he : E*K = K*E) (hf : F*K = -(K*F))
    (ha : M * A = (E+F)*M) (x : Bits T) :
    (E+sProd x • F) * (mask K x * M) = mask K x * M * A := by
  rw [← Matrix.mul_assoc,Matrix.add_mul,mask_even he,Matrix.smul_mul,mask_odd hf,
    smul_smul,sProd_sq,one_smul,← Matrix.mul_add,Matrix.mul_assoc,← ha,Matrix.mul_assoc]

theorem mask_leg (hk : K * K = 1) {d s : ℝ} (hd : d*d = 1)
    (hb : M * B = d • (K * L * M)) (x : Bits T) (i : T)
    (hs : L * mask K x = s • (mask K x * L)) :
    L * (mask K x * M) = (s*d) • (mask K (flip i x) * M * B) := by
  rw [Matrix.mul_assoc _ M B,hb,Matrix.mul_smul,← Matrix.mul_assoc _ (K * L) M,
    ← Matrix.mul_assoc _ K,mask_next hk,smul_smul,mul_assoc,hd,mul_one,
    ← Matrix.mul_assoc L,hs,Matrix.smul_mul]

end Pulse

end Kondo
