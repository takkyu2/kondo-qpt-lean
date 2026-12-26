module

public import Kondo.CubicProduct
public import Kondo.CubicBeta

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Cubic

open DOS Real
open scoped ComplexConjugate

variable {m n N : ℕ} {d s x y g T : ℝ} {K : Cube m → Cube m → ℝ}
  {w f v : Cube m → ℝ}

open Reverse

theorem bump_formula (i : Period m) : bump i = ‖1+root i‖^2 / 4 := by
  rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,Complex.normSq_eq_norm_sq,
    root_norm,one_mul,Complex.conj_re,bump]
  ring

theorem mean_bump (hn : n < 4*m+6) :
    (∑ i : Period m, bump i ^ n) = ((4*m+6 : ℕ) : ℝ) * wall n := by
  simp only [bump_formula,div_pow,← pow_mul,← sum_div]
  rw [Trinomial.two hn,wall_formula,central,Trinomial.bin,Nat.centralBinom,mul_div_assoc]

theorem mean_walk (hn : n < 4*m+6) :
    τ (fun k : Cube m => walk k^n) = wall n ^ 3 := by
  rw [τ,← Equiv.sum_comp (grid m) (fun k => walk k^n),← Fintype.card_congr (grid m)]
  have he (k : CubeFreq m) : walk (grid m k) = bump k.1 * bump k.2.1 * bump k.2.2 := rfl
  simp only [he,CubeFreq,Fintype.sum_prod_type,mul_pow,← Finset.mul_sum,← Finset.sum_mul,
    mean_bump hn,Fintype.card_prod,Period,ZMod.card,Nat.cast_mul]
  push_cast
  field_simp

end Cubic

end Kondo
