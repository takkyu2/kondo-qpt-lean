module

public import Kondo.ThermoTrial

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

theorem action_eq (L : Levels A) (ha : Aᵀ = A) (ht : 0 < T) (B : Op V) :
    action L (mass L T) B T = free A T + gibbs A T false (B-A) := by
  rw [avg L ha]
  have hh (i : Config V) :
      mass L T i * (T * Real.log (mass L T i) + L.rep B i i) =
        mass L T i * free A T + mass L T i * L.rep (B-A) i i := by
    rw [mass_free L ha ht,map_sub,Matrix.sub_apply,L.rep_self,Matrix.diagonal_apply_eq]
    ring
  simp only [action,hh,sum_add_distrib,← Finset.sum_mul,mass_sum L ha,one_mul]

theorem tangent (ha : Aᵀ = A) (hb : Bᵀ = B) (ht : 0 < T) :
    free B T ≤ free A T + gibbs A T false (B-A) := by
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  obtain ⟨M⟩ := Levels.exists_of_symm hb
  have hh := compare L M hb ht _ (mass_pos L ha T)
  simpa only [mass_sum L ha,sub_self,mul_zero,one_mul,zero_add,action_eq L ha ht] using hh

end Thermo

end Kondo
