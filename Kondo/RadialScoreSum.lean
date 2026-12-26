module

public import Kondo.RadialSix
public import Kondo.RevCoeff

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

theorem summary (N n : ℕ) [NeZero N] (a b c : ℂ) :
    score N n a b c =
    (3/2)*mom N (n+1)*(size a b c-mean a b c)+3*Reverse.delta N n*mean a b c := by
  let f := fun x y z (j : Torus N) => rev j^n * ‖tri x y z j‖^2
  have ht (j : Torus N) :
      f a b c j + f b a c j + f a c b j + f b c a j + f c a b j + f c b a j =
      6*((3/2)*rev j^(n+1)*(size a b c-mean a b c)+
        3*(rev j^n-rev j^(n+1))*mean a b c) := by
    unfold f
    rw [← mul_add,← mul_add,← mul_add,← mul_add,← mul_add,six,pow_succ,rev]
    ring
  have hu : score N n a b c + score N n b a c + score N n a c b +
      score N n b c a + score N n c a b + score N n c b a =
      6*((3/2)*mom N (n+1)*(size a b c-mean a b c)+3*Reverse.delta N n*mean a b c) := by
    have hx := sum_congr (s₁ := univ) rfl fun j _ => ht j
    simp only [f,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul] at hx
    simp only [score,DOS.avg,mom,Reverse.delta,← add_div]
    rw [hx]
    ring
  rw [swap_left N n b a,swap_right N n a c,swap_right N n b c,swap_left N n b a,
    swap_left N n c a,swap_right N n a c,swap_left N n c b,swap_right N n b c,swap_left N n b a] at hu
  linarith only [hu]

end Radial

end Kondo
