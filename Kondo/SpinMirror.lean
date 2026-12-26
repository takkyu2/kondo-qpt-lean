module

public import Kondo.YFlip

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

def mirrorMap : (Config V → ℝ) ≃ₗ[ℝ] Op W where
  toFun v := raw h v * Yall W
  invFun X := (raw h).symm (X * (Yall W)ᵀ)
  left_inv v := by dsimp only; rw [Matrix.mul_assoc,Yall_inv.1,mul_one,LinearEquiv.symm_apply_apply]
  right_inv X := by dsimp only; rw [LinearEquiv.apply_symm_apply,Matrix.mul_assoc,Yall_inv.2,mul_one]
  map_add' _ _ := by rw [map_add,add_mul]
  map_smul' _ _ := by rw [map_smul,smul_mul_assoc]; rfl

omit [Fintype V] in
theorem at_map (v : Config V → ℝ) :
    mirrorMap h v = raw h v * Yall W := rfl

theorem maps_pair (u v : Config V → ℝ) : pair (mirrorMap h u) (mirrorMap h v) = u ⬝ᵥ v := by
  rw [at_map,at_map,← raw_pair h u v,pair,pair,transpose_mul,← Matrix.mul_assoc,
    trace_mul_cycle,← Matrix.mul_assoc,Yall_inv.1,one_mul]

theorem m_left (i : W) (A : Atom) (v : Config V → ℝ) :
    mirrorMap h (atSite (l i) A *ᵥ v) = atSite i A * mirrorMap h v := by
  rw [at_map,at_map,raw_left,Matrix.mul_assoc]

theorem m_right (i : W) {A : Atom} (ha : skew A) (v : Config V → ℝ) :
    mirrorMap h (atSite (r i) A *ᵥ v) = -(mirrorMap h v * atSite i A) := by
  rw [at_map,at_map,raw_right,Matrix.mul_assoc,flip_site ha,mul_neg,mul_neg,Matrix.mul_assoc]

end Mirror

end Kondo
