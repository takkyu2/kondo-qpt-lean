module

public import Kondo.GridFold
public import Kondo.RouteInject

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

open Routes
attribute [local irreducible] atoms table cells
variable [NeZero N]

theorem expand (k : Freq N) (z : Z) (n : ℕ) :
    profile k ^ (n+1) * (tone k z).re = ∑ t ∈ atoms,
      (t.1.2:ℝ)/59105652 * (profile k ^ n * (tone k (z+t.2)).re) := by
  have he := congrArg Complex.re (congrArg (fun w => tone k z * w) (profile_complex k))
  rw [Finset.mul_sum] at he
  have hh (t : Routes.Atom) :
      tone k z * ((t.1.2:ℂ)*tone k t.2) = (t.1.2:ℂ)*tone k (z+t.2) := by rw [tone_add]; ring
  simp only [hh,Complex.re_sum,Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
    Complex.ofReal_re,Complex.ofReal_im] at he
  norm_num at he
  have ht (t : Routes.Atom) : (t.1.2:ℝ)/59105652 * (profile k ^ n * (tone k (z+t.2)).re) =
      (profile k ^ n/59105652) * ((t.1.2:ℝ)*(tone k (z+t.2)).re) := by ring
  simp only [ht,← Finset.mul_sum,he,pow_succ]
  ring

theorem next (N : ℕ) [NeZero N] (z : Z) (n : ℕ) :
    moment N (n+1) z = ∑ t ∈ atoms,
      (t.1.2:ℝ)/59105652 * moment N n (z+t.2) := by
  simp only [moment,avg,expand]
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum,mul_div_assoc]

end Grid

end Kondo
