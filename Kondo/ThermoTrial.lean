module

public import Kondo.ThermoDual

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Thermo

open Choi Mirror

variable {V W D I : Type} [Fintype V] [Fintype W] [Fintype D] [Fintype I] [DecidableEq I]
  {l r : W → V} (h : Function.Bijective (Sum.elim l r))
  {J K : V → V → ℝ} {η f a b : V → ℝ} {σ : W → ℝ} {Z : Atom}
  {A B X Y : Op V} {c d t T : ℝ}

def action (L : Levels A) (p : Config V → ℝ) (B : Op V) (T : ℝ) :=
  ∑ i, p i * (T*Real.log (p i) + L.rep B i i)

theorem compare (L : Levels A) (M : Levels B) (hb : Bᵀ = B) (ht : 0 < T)
    (p : Config V → ℝ) (hp : ∀ i, 0 < p i) :
    T*((∑ i, p i)-1) + (∑ i, p i)*free B T ≤ action L p B T := by
  have hh (i j : Config V) :
      T*transition L M i j*(p i-mass M T j) + transition L M i j*p i*free B T ≤
        transition L M i j * (p i*(T*Real.log (p i) + M.e j)) := by
    have hx := mul_le_mul_of_nonneg_left
      (scalar_dual (hp i) (mass_pos M hb T j))
      (mul_nonneg ht.le (trans_pos L M i j))
    linarith only [hx,congrArg (fun x => transition L M i j * p i * x) (mass_free M hb ht j)]
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hh i j
  have hq : (∑ i, ∑ j, transition L M i j * mass M T j) = 1 := by
    rw [sum_comm]
    simp only [trans_symm L M,← Finset.sum_mul,trans_mass,one_mul,mass_sum M hb]
  have hr (i : Config V) :
      ∑ j, transition L M i j * (p i*(T*Real.log (p i) + M.e j)) =
      p i*(T*Real.log (p i) + L.rep B i i) := by
    rw [trans_mean L M]
    simp only [mul_add,sum_add_distrib,← Finset.sum_mul,trans_mass,one_mul,
      mul_left_comm (transition L M i _) (p i),← Finset.mul_sum]
  have hl (i : Config V) :
      ∑ j, (T*transition L M i j*(p i-mass M T j) + transition L M i j*p i*free B T) =
      T*(p i-∑ j, transition L M i j * mass M T j) + p i*free B T := by
    simp only [sum_add_distrib,mul_assoc T,← Finset.mul_sum,mul_sub,sum_sub_distrib,
      ← Finset.sum_mul,trans_mass,one_mul]
  simp only [hl,hr,sum_add_distrib,← Finset.mul_sum,sum_sub_distrib,hq,
    ← Finset.sum_mul] at hs
  exact hs

end Thermo

end Kondo
