module

public import Kondo.MeshPeak

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {I : Type} [Fintype I] [DecidableEq I] {Ω D A B : Matrix I I ℝ}
  {f u v : I → ℝ} {s t r : ℝ}

/-- One directed edge with arbitrary sign. -/
theorem edge {x y u v e b : ℝ} (hm : u^2+v^2 ≤ x^2+y^2) (he : e^2 = 1) :
    (b*(e*u-x))^2 ≤ 2*(x*(b^2*(x-e*u))+y*(b^2*(y-e*v))) := by
  have he' : (e*u)^2+(e*v)^2 ≤ x^2+y^2 := by rw [mul_pow,mul_pow,he,one_mul,one_mul];exact hm
  rw [mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left he' (sq_nonneg b),
    mul_nonneg (sq_nonneg b) (sq_nonneg (y-e*v))]

omit [DecidableEq I]

theorem Peak.weaken (p : Peak Ω D) : Peak Ω 0 := by
  intro u v i h
  rw [Matrix.zero_mulVec,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0)]
  exact (sq_nonneg _).trans (p u v i h)

theorem Peak.add (p : Peak Ω D) (q : Peak A B) : Peak (Ω + A) D := by
  intro u v i h
  have he := q.weaken u v i h
  simp only [Matrix.zero_mulVec,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow] at he
  rw [Matrix.add_mulVec,Matrix.add_mulVec,Pi.add_apply,Pi.add_apply]
  linarith only [p u v i h,he]

theorem Peak.add_right (p : Peak Ω D) (q : Peak A B) : Peak (Ω + A) B :=
  add_comm A Ω ▸ q.add p

end Mesh

end Kondo
