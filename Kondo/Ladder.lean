module

public import Kondo.Witness

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

variable {e : ℝ} {X Y P N : Panels V} {s a b : Bits V}

theorem axis_trans : axialᵀ = axial := by
  simp [axial,locZ,elZ,transpose_mul]

theorem axis_plus : comm axial plus = plus := by
  have hh := axial_eq
  unfold comm at hh
  have hh' : axial = (1/2:ℝ) • (plus*plusᵀ-plusᵀ*plus) := by
    rw [hh,smul_smul]; norm_num
  rw [hh',comm,smul_mul_assoc,mul_smul_comm]
  simp +decide [plus,raiseS,raising,transpose_add,add_mul,mul_add,sub_mul,mul_sub,E_mul]
  module

theorem axis_total (V : Type) [Fintype V] :
    total V axial * total V plus - total V plus * total V axial = total V plus := by
  rw [show total V plus = ∑ i, atSite i plus from rfl,Finset.mul_sum,Finset.sum_mul,
    ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => (total_local _ _ _).trans (by rw [axis_plus])

theorem axis_lower (V : Type) [Fintype V] :
    total V axial * (total V plus)ᵀ =
      (total V plus)ᵀ * total V axial - (total V plus)ᵀ := by
  have hz : (total V axial)ᵀ = total V axial := by rw [total_trans,axis_trans]
  have ht := congrArg Matrix.transpose (axis_total V)
  rw [transpose_sub,transpose_mul,transpose_mul,hz] at ht
  have he {A B D : Op V} (h : A-B=D) : B=A-D := by rw [← h]; abel
  exact he ht

theorem axis_H (o : V → ℕ) (g u : ℝ) (hs : ∀ i j, J i j = J j i) :
    total V axial * H o J g u = H o J g u * total V axial := by
  have hp := plus_H o J g u
  have hm := minus_H o J g u hs
  have ht : ((2:ℝ) • total V axial) * H o J g u = H o J g u * ((2:ℝ) • total V axial) := by
    rw [← total_su,comm,sub_mul,mul_sub,mul_assoc,hm,← mul_assoc,hp,mul_assoc,
      mul_assoc (total V plus)ᵀ,hp,← mul_assoc (total V plus)ᵀ,hm,mul_assoc]
  rw [smul_mul_assoc,mul_smul_comm] at ht
  exact (smul_right_injective (M := Op V) (show (2:ℝ) ≠ 0 by norm_num)) ht

theorem ladder_identity {z : ℝ} (hv : total V axial *ᵥ v = z • v) :
    ((total V plus)ᵀ *ᵥ v) ⬝ᵥ ((total V plus)ᵀ *ᵥ v) -
      (total V plus *ᵥ v) ⬝ᵥ (total V plus *ᵥ v) = 2*z*(v ⬝ᵥ v) := by
  have he := congrArg (fun M : Op V => v ⬝ᵥ M *ᵥ v) (total_su V)
  simp only [comm,sub_mulVec,dotProduct_sub,← mulVec_mulVec,smul_mulVec,hv,
    dotProduct_smul,smul_eq_mul] at he
  rw [dotProduct_mulVec v,← mulVec_transpose,dotProduct_mulVec v,← mulVec_transpose,
    transpose_transpose,← mul_assoc] at he
  exact he

structure Dark (o : V → ℕ) (J : V → V → ℝ) (g u e : ℝ) (v : Config V → ℝ) : Prop where
  eig : H o J g u *ᵥ v = e • v
  orth : vacuum V ⬝ᵥ v = 0

namespace Dark

variable {z : ℝ} (h : Dark o J g u e v)
include h

theorem raised : Dark o J g u e (total V plus *ᵥ v) := by
  constructor
  · rw [mulVec_mulVec,← plus_H,← mulVec_mulVec,h.eig,mulVec_smul]
  · rw [dotProduct_mulVec,← mulVec_transpose,minus_vacuum,zero_dotProduct]

theorem lowered (hs : ∀ i j, J i j = J j i) :
    Dark o J g u e ((total V plus)ᵀ *ᵥ v) := by
  constructor
  · rw [mulVec_mulVec,← minus_H o J g u hs,← mulVec_mulVec,h.eig,mulVec_smul]
  · rw [dotProduct_mulVec,← mulVec_transpose,transpose_transpose,plus_vacuum,zero_dotProduct]

theorem cut (hs : ∀ i j, J i j = J j i) (z : ℝ) :
    Dark o J g u e (total V axial *ᵥ v - z • v) := by
  constructor
  · rw [mulVec_sub,mulVec_smul,mulVec_mulVec,← axis_H o g u hs,← mulVec_mulVec,
      h.eig,mulVec_smul,smul_comm z,smul_sub]
  · have hz : (total V axial)ᵀ = total V axial := by rw [total_trans,axis_trans]
    rw [dotProduct_sub,dotProduct_mulVec,← mulVec_transpose,hz,(spin_vacuum V).2.2,
      zero_dotProduct,dotProduct_smul,h.orth,smul_zero,sub_zero]

end Dark

end Fold
end Kondo
