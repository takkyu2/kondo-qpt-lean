module

public import Kondo.RadialSym
public import Kondo.RadialBias

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}

def pivot (u v : ℂ) (j : Torus N) := 1+u*root j.1+v*root j.2
def left (u v : ℂ) (j : Torus N) := 1-‖pivot u v j‖^2/9
def mode (a b c u v : ℂ) (j : Torus N) :=
  a+b*(u*root j.1)+c*(v*root j.2)

theorem left_bounds (hu : ‖u‖=1) (hv : ‖v‖=1) (j : Torus N) :
    0 ≤ left u v j ∧ left u v j ≤ 1 := by
  have hh := (norm_add_le (1+u*root j.1) (v*root j.2)).trans
    (add_le_add_left (norm_add_le (1:ℂ) (u*root j.1)) _)
  rw [norm_one,norm_mul,norm_mul,hu,hv,root_norm,root_norm] at hh
  unfold left pivot
  constructor <;> nlinarith [norm_nonneg (1+u*root j.1+v*root j.2)]

theorem unshift (hn : n+1 < N) (hu : ‖u‖=1) (hv : ‖v‖=1) (a b c : ℂ) :
    DOS.avg (fun j : Torus N => left u v j^n * ‖mode a b c u v j‖^2) = score N n a b c := by
  have hh (i : ZMod N) := shift_mixed hn hv (1+u*root i) (a+b*(u*root i)) c
  have hk (j : ZMod N) := shift_mixed hn hu (1+root j) (a+c*root j) b
  simp only [score,DOS.avg,Torus,Fintype.sum_prod_type]
  congr 1
  have he : ∀ i j : ZMod N, mixed n (1+u*root i) (a+b*(u*root i)) c (root j) =
      mixed n (1+root j) (a+c*root j) b (u*root i) := by
    intro i j
    unfold mixed
    rw [add_right_comm 1,add_right_comm a]
  have hl := sum_congr (s₁ := univ) rfl (fun i _ => hh i)
  simp only [he] at hl
  rw [sum_comm (s := univ) (t := univ) (f := fun i j =>
    mixed n (1+root j) (a+c*root j) b (u*root i))] at hl
  simp only [hk] at hl
  rw [sum_comm (s := univ) (t := univ) (f := fun j i =>
    mixed n (1+root j) (a+c*root j) b (root i))] at hl
  refine hl.trans ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [mixed,rev,band,honeyF,tri,add_right_comm (1:ℂ) (root j),add_right_comm a (c*root j)]

end Radial

end Kondo
