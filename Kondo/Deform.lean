module

public import Kondo.SpinCost
public import Kondo.AbsMin
public import Kondo.BasisQ

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

variable {J K : V → V → ℝ} {F G H' : V → Op V} {A B : W → Op W}
  {u v w : Config V → ℝ}

variable {η f a b : V → ℝ} {Z : Atom}

def bentSpin (K : V → V → ℝ) (η f : V → ℝ) : Op V :=
  rkky K η + ∑ i, ∑ j, (K i j*(f j-f i)) •
    (η i • atSite i locZ - (f i/((2:ℕ):ℝ)) • (1 : Op V))

theorem bentSpin_trans (K : V → V → ℝ) (η f : V → ℝ) :
    (bentSpin K η f)ᵀ = bentSpin K η f := by
  simp only [bentSpin,rkky_trans,transpose_add,transpose_sum,transpose_sub,transpose_smul,
    transpose_one,lift_transpose,z_trans]

theorem bentSpin_const (K : V → V → ℝ) (η : V → ℝ) (c : ℝ) :
    bentSpin K η (fun _ => c) = rkky K η := by simp [bentSpin]

namespace Mirror

theorem shifted (hk : ∀ i j, K i j = K j i) (η f : V → ℝ) :
    bentSpin K η f = (-1/2:ℝ) • score (K - rows K) (component η f locZ) +
      (-1/2:ℝ) • score (rows K) (component η 0 locZ) + (-1/8:ℝ) • core K η := by
  have hr : ∀ i j, (K - rows K) i j = (K - rows K) j i := by
    intro i j
    by_cases he : i = j
    · rw [he]
    simp [rows,he,Ne.symm he,hk i j]
  simp only [bentSpin,unshifted hk,Nat.cast_ofNat,← shift_cost K η f,← shift_form hr]
  rw [score_sub (F := component η 0 locZ)]
  module

theorem bentSpin_copy (hc : Copies h v u w) (hk : RefKernel l r K)
    (he : ∀ i, η (r i) = -η (l i)) (hf : duplicate l r f a b) :
    u ⬝ᵥ bentSpin K η a *ᵥ u + w ⬝ᵥ bentSpin K η b *ᵥ w ≤ 2*(v ⬝ᵥ bentSpin K η f *ᵥ v) := by
  have hz : duplicate l r (0 : V → ℝ) 0 0 := by simp [duplicate]
  have h1 := component_copy h hc (neg_lap h hk) he hf skew_z (Or.inl z_trans)
  have h2 := component_copy h hc (row_kernel h hk) he hz skew_z (Or.inl z_trans)
  have h3 := core_copy h hc hk he
  simp only [shifted hk.sym,add_mulVec,dotProduct_add,smul_mulVec,dotProduct_smul,smul_eq_mul]
  linarith only [h1,h2,h3]

end Mirror

end Kondo
