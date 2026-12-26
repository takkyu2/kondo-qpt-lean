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

theorem Peak.comm (p : Peak Ω D) (hs : 0 < s) (ha : A * Ω = Ω * A) :
    A * green Ω s = green Ω s * A := by
  have hm : A * mass Ω s = mass Ω s * A := by
    rw [mass,mul_add,add_mul,ha,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  calc
    _ = green Ω s * (mass Ω s * A) * green Ω s := by
      rw [← mul_assoc,p.left hs,one_mul]
    _ = _ := by rw [← hm,mul_assoc,mul_assoc,p.right hs,mul_one]

theorem Peak.step (p : Peak Ω D) (hs : 0 < s) (ht : 0 < t) :
    green Ω s = green Ω t + (t^2-s^2) • (green Ω s * green Ω t) := by
  have hm : mass Ω t = mass Ω s + (t^2-s^2) • (1 : Matrix I I ℝ) := by
    rw [mass,mass,add_assoc,← add_smul,add_sub_cancel]
  have he : green Ω s * mass Ω t * green Ω t = green Ω s := by
    rw [mul_assoc,p.right ht,mul_one]
  rw [hm,mul_add,p.left hs,add_mul,one_mul,mul_smul_comm,mul_one,smul_mul_assoc] at he
  exact he.symm

end Mesh

end Kondo
