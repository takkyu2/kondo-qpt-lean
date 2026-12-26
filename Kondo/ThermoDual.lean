module

public import Kondo.ThermoPair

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

theorem scalar_dual {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p-q ≤ p*(Real.log p - Real.log q) := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne',le_sub_iff_add_le,le_div_iff₀ hp] at hh
  linarith only [hh]

def mass (L : Levels A) (T : ℝ) (i : Config V) :=
  Real.exp (-L.e i/T) / trace (heat A T)

theorem mass_pos (L : Levels A) (ha : Aᵀ = A) (T : ℝ) (i : Config V) : 0 < mass L T i :=
  div_pos (Real.exp_pos _) (positive ha T)

theorem mass_sum (L : Levels A) (ha : Aᵀ = A) (T : ℝ) :
    ∑ i, mass L T i = 1 := by
  simp only [mass,← Finset.sum_div,← weights L]
  exact div_self (positive ha T).ne'

theorem mass_free (L : Levels A) (ha : Aᵀ = A) (ht : 0 < T) (i : Config V) :
    T*Real.log (mass L T i) = free A T - L.e i := by
  rw [mass,Real.log_div (Real.exp_pos _).ne' (positive ha T).ne',Real.log_exp,free]
  field_simp
  ring

theorem avg (L : Levels A) (ha : Aᵀ = A) (T : ℝ) (X : Op V) :
    gibbs A T false X = ∑ i, mass L T i * L.rep X i i := by
  apply mul_left_cancel₀ (positive ha T).ne'
  rw [sum_mass L ha,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,mass,mul_div_cancel₀ _ (positive ha T).ne']

end Thermo

end Kondo
