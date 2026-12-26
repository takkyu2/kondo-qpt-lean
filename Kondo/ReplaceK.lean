module

public import Kondo.AuxLine

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

def leadingAt (K : V → V → ℝ) (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) (i : V) :=
  ∑ j, η i * η j * K j i * zz ω j i

def moveCost (J K : V → V → ℝ) (d : ℝ) (i : V) := ∑ j, |K j i - freeK J d j i|

def slopeLoss (J K : V → V → ℝ) (s u d m k : ℝ) (r : V → ℝ) (i : V) :=
  lossR J d m k i + s * Real.sqrt ((2:ℕ):ℝ) * r i * kernelNorm J d i +
    ((2:ℕ):ℝ)*u * (∑ j, freeK J d j i * r j) + (s/((4:ℕ):ℝ)) * moveCost J K d i

theorem replace_kernel (hp : bipartite J η) (K : V → V → ℝ) {ω : Op V →ₗ[ℝ] ℝ}
    (hw : State ω) (d : ℝ) (i : V) :
    |leadingAt K η ω i - leading J η (fun j => zz ω j i) d i| ≤ moveCost J K d i / 4 := by
  have hη (y : V) : |η y| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,sq,hp.1,one_pow]
  rw [leadingAt,leading,← sum_sub_distrib,moveCost,Finset.sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_mul,hη,hη,one_mul,one_mul,
    div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hw.zz_abs _ _) (abs_nonneg _)

theorem Direct.self {d m k : ℝ} {r : V → ℝ} {ω : Op V →ₗ[ℝ] ℝ}
    (h : Direct ω J η g u d m k r) (hg : 0 ≤ g) (hp : bipartite J η)
    (K : V → V → ℝ) (hw : State ω) (i : V) :
    |crossed ω i i + g * leadingAt K η ω i| ≤ slopeLoss J K g u d m k r i := by
  have hh := replace_kernel hp K hw d i
  have hm := mul_le_mul_of_nonneg_left hh (abs_nonneg g)
  rw [← abs_mul,abs_of_nonneg hg,mul_sub,
    show g * (moveCost J K d i / 4) = (g/4) * moveCost J K d i by ring] at hm
  have hv := (abs_add_le _ _).trans (add_le_add hm (h.2.2 i i))
  rw [add_comm (g * _ - _),add_assoc,add_comm (g * _),sub_add_cancel,
    add_comm (g/4 * _)] at hv
  exact hv

end Kondo
