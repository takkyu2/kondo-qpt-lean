module

public import Kondo.Packet
public import Kondo.FlipLeg

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {T b d m : ℝ}

def patchTest (o : V → ℕ) (j : V) (t : Bool) (p : V → ℝ) :=
  (flipper j t)ᵀ * packet o t p

theorem patch_cross (ho : Function.Injective o) (i j : V) (t : Bool) (p : V → ℝ) :
    anti (patchTest o j t p)ᵀ (c o i (!t)) = 0 := by
  have h : anti (patchTest o j t p)ᵀ (c o i (!t)) =
      anti (packet o t p)ᵀ (c o i (!t)) * flipper j t := by
    rw [patchTest,transpose_mul,transpose_transpose,anti,anti,add_mul,mul_assoc,
      flip_c,mul_assoc,mul_assoc]
  rw [h,packet_cross ho]
  cases t <;> simp

theorem patch_dot (ω : Op V →ₗ[ℝ] ℝ) (o : V → ℕ) (g : ℝ) (j : V) (t : Bool) (p : V → ℝ) :
    p ⬝ᵥ spinPatch ω o g j t =
      (g/2) * ω ((patchTest o j t p)ᵀ * c o j (!t)) := by
  rw [patchTest,transpose_mul,transpose_transpose]
  simp only [packet,transpose_sum,transpose_smul,Finset.sum_mul,smul_mul_assoc,
    map_sum,map_smul,smul_eq_mul,Finset.mul_sum,dotProduct,spinPatch,flipper]
  exact sum_congr rfl fun _ _ => by ring

namespace Levels

variable (L : Levels A) (w : Weights (Config V))

theorem test_size (ho : Function.Injective o) (j : V) (t : Bool) (p : V → ℝ) :
    size (L.amp w (patchTest o j t p)) ≤ size p := by
  apply le_of_sq_le_sq _ (nonneg _)
  have h := pair_budget _ _ (flip_car j t) (packet_comm t p (fun i => flip_c o j i t t))
    (packet_comm t p (fun i => flipt_c o j i t t))
  rw [packet_gram ho] at h
  have he := congrArg (L.avg w) h
  rw [map_add,← L.size_anti,← L.size_anti,map_smul,smul_eq_mul,L.avg_one,mul_one] at he
  rw [← he]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Levels

end Kondo
