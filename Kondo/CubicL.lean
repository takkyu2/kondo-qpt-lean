module

public import Kondo.CubicProb
public import Kondo.CubicDir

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

variable {a : ℝ}

def cutRow (m : ℕ) (d a : ℝ) (i : Cube m) :=
  kernel m d i - if i = 0 then a/8 else 0

theorem local_total (m : ℕ) (d a : ℝ) : total (cutRow m d a) = strength m d a := by
  simp only [cutRow,total,strength,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte]

theorem local_hat (k : Cube m) :
    hat (cutRow m d a) k = hat (kernel m d) k-a/8 := by
  simp only [hat,cutRow,sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,
    ↓reduceIte,co,char_zero,Complex.one_re,mul_one]

theorem L_prob (hd : 0 < d) (hu : a/8 ≤ kernel m d 0) (hc : 0 < strength m d a) :
    ∃ w : Cube m → ℝ, Prob w ∧ L d a = hat w := by
  have hs : Sym (cutRow m d a) := fun i => by
    simp only [cutRow,kernel_sym m hd i,neg_eq_zero]
  have hn : ∀ i, 0 ≤ cutRow m d a i := by
    intro i
    by_cases hi : i = 0
    · simpa [cutRow,hi] using sub_nonneg.mpr hu
    simpa [cutRow,hi] using kernel_nonneg m hd i
  have hp := prob_of_row hs hn ((local_total m d a).symm ▸ hc)
  refine ⟨_,hp,?_⟩
  funext k
  rw [L,← local_hat,← local_total]
  simp only [hat,Finset.sum_div,div_mul_eq_mul_div]

end Cubic

end Kondo
