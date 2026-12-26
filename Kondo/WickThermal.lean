module

public import Kondo.WickCut
public import Kondo.AvgLeg
public import Kondo.GibbsQ
public import Kondo.CutFermi

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {V : Type} [Fintype V] {A X : Op V} {e T : ℝ}

/-- One imaginary-time eigenoperator of the physical many-body Hamiltonian. -/
def Line (A X : Op V) (e : ℝ) := comm X A = e • X

theorem Line.tr (h : Line A X e) (ha : Aᵀ = A) : Line A Xᵀ (-e) := by
  have he := congrArg Matrix.transpose h
  rw [comm_trans,ha,transpose_smul,comm_swap] at he
  rw [Line,neg_smul,← he,neg_neg]

theorem Line.on_shell (h : Line A X e) (L : Levels A) (i j : Config V)
    (hn : L.rep X i j ≠ 0) : L.e j - L.e i = e := by
  have he := L.gap_rep X i j
  rw [show comm X A = _ from h,map_smul,Matrix.smul_apply,smul_eq_mul] at he
  exact mul_right_cancel₀ hn he.symm

theorem Line.move (h : Line A X e) (ha : Aᵀ = A) (t : ℝ) :
    Slab.motion A X t = Real.exp (-t*e) • X := by
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  apply Slab.rep_inj L
  ext i j
  rw [Slab.motion,L.rep_mul,L.rep_mul,Slab.exp_chart,Slab.exp_chart,Matrix.mul_diagonal,
    Matrix.diagonal_mul,map_smul,Matrix.smul_apply,smul_eq_mul]
  by_cases hn : L.rep X i j = 0
  · simp [hn]
  rw [mul_right_comm,← Real.exp_add,← h.on_shell L i j hn]
  congr 2
  ring

theorem Line.trace_right (h : Line A X e) (ha : Aᵀ = A) (ht : 0 < T) (Y : Op V) :
    gibbs A T false (Y * X) = fermi T e * gibbs A T false (anti Y X) := by
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  rw [L.grand_eq ht,← transpose_transpose Y,← L.equal_time,Levels.equilibrium,← L.amp_anti,Finset.mul_sum]
  refine sum_congr rfl fun ⟨i,j⟩ _ => ?_
  by_cases hn : L.rep X i j = 0
  · simp [Levels.amp,hn]
  rw [Levels.freq,h.on_shell L i j hn,mul_comm]

theorem Line.trace_left (h : Line A X e) (ha : Aᵀ = A) (ht : 0 < T) (Y : Op V) :
    gibbs A T false (X * Y) = fermi T (-e) * gibbs A T false (anti X Y) := by
  have hs := h.trace_right ha ht Y
  rw [anti,add_comm,map_add] at hs
  rw [anti,map_add,fermi_reflect]
  linarith only [hs]

end Wick

end Kondo
