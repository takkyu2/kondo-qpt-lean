module

public import Kondo.BitStep

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker

namespace Kondo

namespace Pulse

open Choi Fold

variable {T I D : Type} [Fintype T] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

/-- Include the physical space in the sector with the specified labels. -/
def port (I : Type) [DecidableEq I] (x : Bits T) : Matrix (Bits T × I) I ℝ :=
  Matrix.of fun z j => if z.1 = x then (1 : Matrix I I ℝ) z.2 j else 0

omit [Fintype D] [DecidableEq D] in
theorem port_left (x : Bits T) (X : Matrix (Bits T × I) D ℝ) (i : I) (d : D) :
    ((port I x)ᵀ * X) i d = X (x,i) d := by
  simp [port,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

omit [Fintype D] [DecidableEq D] in
theorem port_right (x : Bits T) (X : Matrix D (Bits T × I) ℝ) (i : I) (d : D) :
    (X * port I x) d i = X d (x,i) := by
  simp [port,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

omit [Fintype D] [DecidableEq D] in
theorem port_id (x y : Bits T) :
    (port I x)ᵀ * port I y = if x=y then 1 else 0 := by
  ext i j
  rw [port_left]
  split <;> simp_all [port]

omit [Fintype D] [DecidableEq D] in
theorem port_ext {X Y : Matrix D (Bits T × I) ℝ}
    (he : ∀ x : Bits T, (X * port I x : Matrix D I ℝ) = Y * port I x) : X = Y := by
  ext d ⟨x,i⟩
  exact (port_right x X i d).symm.trans ((congrArg (fun M : Matrix D I ℝ => M d i) (he x)).trans (port_right x Y i d))

theorem vacuum : vac T I = port I (down T) * (port I (down T))ᵀ := by
  apply port_ext (T := T) (I := I) (D := Bits T × I)
  intro x
  rw [Matrix.mul_assoc,port_id]
  ext ⟨a,i⟩ j
  rw [port_right]
  by_cases h : down T = x
  · subst x
    by_cases he : a = down T <;> simp [he,port,vac]
  by_cases he : a=x <;> simp [vac,he,h,Ne.symm h]

theorem port_bank : (∑ x : Bits T, port I x * (port I x)ᵀ) = 1 := by
  apply port_ext (T := T) (I := I) (D := Bits T × I)
  intro x
  rw [Matrix.sum_mul,Matrix.one_mul]
  have hh (y : Bits T) : port I y * (port I y)ᵀ * port I x = if y=x then port I y else 0 := by
    rw [Matrix.mul_assoc,port_id]; split <;> simp
  simp [hh]

end Pulse

end Kondo
