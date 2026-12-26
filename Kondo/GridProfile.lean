module

public import Kondo.GridCos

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

def profile (k : Axis → ZMod N) :=
  (∑ e ∈ table, (faces e.1 * e.2 : ℝ) * shape k e.1) / 59105652

theorem profile_complex (k : Axis → ZMod N) :
    (∑ t ∈ atoms, (t.1.2 : ℂ)*tone k t.2) = 59105652 * (profile k : ℂ) := by
  rw [atoms,sum_sigma,profile,Complex.ofReal_div,Complex.ofReal_ofNat,
    mul_div_cancel₀ _ (by norm_num),Complex.ofReal_sum]
  refine sum_congr rfl fun e _ => ?_
  dsimp only
  rw [← Finset.mul_sum,box_tone]
  push_cast
  ring

theorem profile_hat (k : Cube m) : profile k = hat (prob m) k := by
  have he := congrArg Complex.re (profile_complex k)
  simp only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he
  rw [hat]
  simp only [prob,div_mul_eq_mul_div,← Finset.sum_div,counts_sum]
  rw [eq_div_iff (by norm_num),mul_comm]
  norm_num at he
  exact he.symm

theorem profile_abs (k : Cube m) : |profile k| ≤ 1 := by
  rw [profile_hat]
  exact (prob_ok m).bound k

end Grid

end Kondo
