module

public import Kondo.KinWall

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

open Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {J : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  (hw : Wall J η l r σ) (hp : bipartite J η)

theorem reshape_H (hj : ∀ i j, J i j = J j i) (g u : ℝ) (v : Config V → ℝ) :
    let A := H (ordering W) (partJ J l) g u
    reshape hw hp (H (priority hw.sides) J g u *ᵥ v) =
      A * reshape hw hp v + reshape hw hp v * A -
      jump (wallJ J η l r σ) (reshape hw hp v) := by
  dsimp only [H]
  rw [add_mulVec,map_add,channel_decomp hw hp hj,sides hw.sides]
  change _ + reshape hw hp (((∑ i, atSite (l i) (onsite g u)) +
    ∑ i, atSite (r i) (onsite g u)) *ᵥ v) = _
  simp only [add_mulVec,sum_mulVec,map_sum,map_add,reshape,
    turn_l _ _ (double_h g u),turn_r _ _ _ (particle_h _ g u),
    add_mul,mul_add,Finset.sum_mul,Finset.mul_sum]
  unfold onsite
  abel

theorem particle_el (a : ℝ) : elZᵀ * particle a = particle a * (-elZ) := by
  simp +decide [elZ,particle,lower,add_mul,sub_mul,mul_add,mul_sub,mul_neg,
    E_mul,transpose_add,transpose_sub,transpose_smul]
  module

theorem double_el : double * elZ = elZ * double := by
  simp +decide [double,elZ,lower,add_mul,sub_mul,mul_add,mul_sub,E_mul,transpose_add,transpose_sub]
  module

theorem reshape_z (v : Config V → ℝ) (i : W) :
    reshape hw hp (atSite (l i) locZ *ᵥ v) = atSite i locZ * reshape hw hp v ∧
    reshape hw hp (atSite (r i) locZ *ᵥ v) = -(reshape hw hp v * atSite i locZ) ∧
    reshape hw hp (atSite (l i) elZ *ᵥ v) = atSite i elZ * reshape hw hp v ∧
    reshape hw hp (atSite (r i) elZ *ᵥ v) = -(reshape hw hp v * atSite i elZ) := by
  have hneg (A : Atom) : atSite i (-A) = -(atSite i A) := by
    rw [← zero_sub,lift_sub,lift_zero,zero_sub]
  simp only [reshape,turn_l _ _ double_z,turn_l _ _ double_el,
    turn_r _ _ _ (particle_z _),turn_r _ _ _ (particle_el _),hneg,mul_neg,and_self]

end Clifford

end Kondo
