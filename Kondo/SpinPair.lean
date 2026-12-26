module

public import Kondo.CapState

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

/-- Localized spins only. The diagonal is retained, giving 3/4 there. -/
def spinPair (i j : V) : Op V :=
  atSite i locZ * atSite j locZ +
  (1/((2:ℕ):ℝ):ℝ) • (atSite i raiseS * atSite j raiseSᵀ + atSite i raiseSᵀ * atSite j raiseS)

theorem spinPair_trans (i j : V) : (spinPair i j)ᵀ = spinPair i j := by
  simp only [spinPair,transpose_add,transpose_smul,transpose_mul,lift_transpose,
    z_trans,transpose_transpose]
  by_cases h : i = j
  · subst j
    rfl
  rw [disjoint_sites (Ne.symm h) locZ locZ,disjoint_sites (Ne.symm h) raiseS raiseSᵀ,
    disjoint_sites (Ne.symm h) raiseSᵀ raiseS,add_comm (atSite i raiseSᵀ * _)]

theorem cap_pair (i j : V) : Cap (spinPair i j) (5/4) := by
  have hh := ((cap_z i).mul (cap_z j)).add
    ((((cap_up i).mul (cap_down j)).add ((cap_down i).mul (cap_up j))).scale (1/2))
  exact hh.mono (by norm_num)

theorem comm_addR (A B C : Op V) : comm A (B+C) = comm A B + comm A C := by
  simp only [comm,mul_add,add_mul]
  abel

theorem spinPair_idle (A : Op V) (i j : V)
    (h : ∀ k, comm A (atSite k locZ) = 0 ∧ comm A (atSite k raiseS) = 0 ∧
      comm A (atSite k raiseSᵀ) = 0) :
    comm A (spinPair i j) = 0 := by
  rw [spinPair,comm_addR,comm_smulR,comm_addR]
  simp only [comm_right,(h i).1,(h i).2.1,(h i).2.2,(h j).1,(h j).2.1,(h j).2.2,
    zero_mul,mul_zero,zero_add,smul_zero]

theorem pair_out (k i j : V) (hi : k ≠ i) (hj : k ≠ j) :
    comm (atSite k locZ) (spinPair i j) = 0 := by
  rw [spinPair,comm_addR,comm_smulR,comm_addR]
  simp only [comm_right,comm_eq.mpr (disjoint_sites hi locZ _),
    comm_eq.mpr (disjoint_sites hj locZ _),zero_mul,mul_zero,zero_add,smul_zero]

theorem spinPair_c (o : V → ℕ) (k : V) (s : Bool) (i j : V) :
    comm (c o k s) (spinPair i j) = 0 := by
  apply spinPair_idle
  intro l
  have hh (t : Bool) : atSite l (turn t) * c o k s = c o k s * atSite l (turn t) := by
    by_cases h : l = k
    · subst l
      rw [c,← mul_assoc,← jw_here,mul_assoc,← lift_mul,turn_lower,lift_mul,mul_assoc]
    exact site_even_c o h (turn_even t) s
  exact ⟨comm_eq.mpr (z_c o l k s).symm,comm_eq.mpr (hh true).symm,
    comm_eq.mpr (hh false).symm⟩

end Kondo
