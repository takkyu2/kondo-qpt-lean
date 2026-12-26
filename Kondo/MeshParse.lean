module

public import Kondo.MeshMix
public import Kondo.MeshSquare
public import Kondo.MeshWeight
public import Kondo.MeshCharge

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {H : Matrix V V ℝ} {E : Levels H} {F G : V → Matrix I I ℝ}

omit [DecidableEq I] in
theorem parseval (E : Levels H) (F : V → Matrix I I ℝ) (i : I) (x : V) :
    ∑ y, modal E F (i,x) y ^ 2 = ∑ k, E.U x k^2 * ∑ j, F k i j ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset V))]
  refine sum_congr rfl fun j _ => ?_
  let f := fun k => E.U x k * F k i j
  have hh : (fun y => modal E F (i,x) (j,y)) = E.U *ᵥ f := by
    funext y
    simp only [modal,of_apply,Matrix.mulVec,dotProduct,f]
    exact sum_congr rfl fun k _ => by ring
  have hs := congrArg (fun t : ℝ => t^2) (size_iso E.left f)
  rw [size_sq,size_sq,← hh] at hs
  simpa only [f,mul_pow] using hs

variable {m : ℕ} {r : ℝ}

omit [DecidableEq I] in
theorem parse_bound (E : Levels (oneBody (cubeJ m))) (F : Cube m → Matrix I I ℝ)
    (hr : 0 ≤ r) (h : ∀ k, Rows (F k) (r*weight (E.e k))) :
    Rows (modal E F) (4*r) := by
  rintro ⟨i,x⟩
  rw [parseval]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_row E x) hr)
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro k _
  exact (mul_le_mul_of_nonneg_left (h k i) (sq_nonneg _)).trans_eq (by ring)

theorem pin_bound (E : Levels (oneBody (cubeJ m))) (F : Cube m → Matrix I I ℝ)
    (hr : 0 ≤ r) (h : ∀ k, schur (F k) ≤ r*weight (E.e k)) (i : I) (x y : Cube m) :
    ∑ j, |modal E F (i,x) (j,y)| ≤ 4*r := by
  apply le_trans (modal_row E F i x y)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_cross E x y) hr)
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro k _
  exact (mul_le_mul_of_nonneg_left (h k) (by positivity)).trans_eq (by ring)

end Mesh

end Kondo
