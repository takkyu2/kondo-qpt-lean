module

public import Kondo.CubicHartley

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

def Sym (w : Cube m → ℝ) : Prop := ∀ z, w (-z) = w z

def hat (w : Cube m → ℝ) (k : Cube m) := ∑ z, w z * co k z

def τ (w : Cube m → ℝ) := (∑ k, w k) / (Fintype.card (Cube m) : ℝ)

theorem co_symm (k i : Cube m) : co k i = co i k := by rw [co,co,char_symm]
theorem si_symm (k i : Cube m) : si k i = si i k := by rw [si,si,char_symm]

theorem hat_sym (w : Cube m → ℝ) : Sym (hat w) := fun k =>
  sum_congr rfl fun i _ => by rw [co_symm (-k),co_neg,co_symm]

theorem Sym.odd (hw : Sym w) (k : Cube m) : (∑ i, w i * si k i) = 0 := by
  have hh := Equiv.sum_comp (Equiv.neg (Cube m)) (fun i => w i * si k i)
  simp only [Equiv.neg_apply,hw _,si_neg,mul_neg,sum_neg_distrib] at hh
  linarith

theorem Sym.reflect (hw : Sym w) (i : Cube m) : τ (fun k => hat w k * co k i) = w i := by
  have ht (j k : Cube m) : co k j * co k i = (co k (j-i) + co k (j+i))/2 := by
    simp only [co,sub_eq_add_neg,char_add,char_neg,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  unfold τ hat
  simp only [Finset.sum_mul,mul_assoc,ht]
  rw [sum_comm]
  simp only [← Finset.mul_sum,← sum_div,sum_add_distrib,co_sum,sub_eq_zero,
    add_eq_zero_iff_eq_neg,mul_div_assoc',mul_add,mul_ite,mul_zero]
  simp only [sum_ite_eq',mem_univ,↓reduceIte,hw i]
  field_simp [(volume m).ne']
  ring

end Cubic

end Kondo
