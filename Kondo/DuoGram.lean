module

public import Kondo.SliceCap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {V : Type} [Fintype V] {X Y Z : Op V} {d k : ℝ}

theorem order_defect (hx : Cap X k) (hy : Cap Y k)
    (ha : Cap (anti X Yᵀ) d) (hb : Cap (anti Xᵀ Yᵀ) d) :
    Cap ((X*Y)ᵀ * (X*Y) - Xᵀ * X * (Yᵀ * Y)) (2*d*k^2) := by
  have he : (X*Y)ᵀ * (X*Y) - Xᵀ * X * (Yᵀ * Y) =
      anti Xᵀ Yᵀ * X * Y - Xᵀ * anti X Yᵀ * Y := by
    simp only [anti,transpose_mul,add_mul,mul_add,mul_assoc]
    abel
  rw [he]
  exact (((hb.mul hx).mul hy).sub ((hx.tr.mul ha).mul hy)).mono (le_of_eq (by ring))

theorem duo_defect (hx : Cap X k) (hy : Cap Y k) (hz : Cap Z (k^2))
    (h : Cap (Z-X*Y) (d/2)) (ha : Cap (anti X Yᵀ) d) (hb : Cap (anti Xᵀ Yᵀ) d) :
    Cap (Zᵀ * Z - Xᵀ * X * (Yᵀ * Y)) (3*d*k^2) := by
  have he : Zᵀ * Z - Xᵀ * X * (Yᵀ * Y) =
      (Z-X*Y)ᵀ * Z + (X*Y)ᵀ * (Z-X*Y) +
      ((X*Y)ᵀ * (X*Y) - Xᵀ * X * (Yᵀ * Y)) := by
    rw [transpose_sub,sub_mul,mul_sub]
    abel
  rw [he]
  exact (((h.tr.mul hz).add ((hx.mul hy).tr.mul h)).add
    (order_defect hx hy ha hb)).mono (le_of_eq (by ring))

end Pulse

end Kondo
