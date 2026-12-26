module

public import Kondo.ShearComm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology Set NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi

variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype T]

structure Exterior (U : T → Matrix I I ℝ) : Prop where
  nil : ∀ i, U i * U i = 0
  skew : ∀ i j, U i * U j = -(U j * U i)
  cross : ∀ i j, i ≠ j → U i * (U j)ᵀ = -((U j)ᵀ * U i)

def link (U : T → Matrix I I ℝ) (t : T → ℝ) (i : T) := t i • (U i ⊗ₖ U i)

def duoTag (U : T → Matrix I I ℝ) (w v : T → ℝ) (i : T) :=
  tag (U i) (w i) ⊗ₖ tag (U i) (v i)

variable {U : T → Matrix I I ℝ} {w v t : T → ℝ} {i j : T}

omit [DecidableEq I] [Fintype T] in
theorem Exterior.comm (h : Exterior U) (i j : T) :
    Commute (link U t i) (link U t j) :=
  ((twin_comm (h.skew i j) (h.skew i j)).smul_left _).smul_right _

omit [DecidableEq I] [Fintype T] in
theorem Exterior.trans (h : Exterior U) (hij : i ≠ j) :
    Commute (link U t i)ᵀ (link U t j) := by
  rw [link,transpose_smul,dagger]
  exact (((twin_comm (h.cross j i hij.symm) (h.cross j i hij.symm)).symm).smul_left _).smul_right _

omit [Fintype T] in
theorem Exterior.sep (h : Exterior U) (hij : i ≠ j) :
    Commute (link U t i) (duoTag U w v j) :=
  (same (tag_comm (h.skew i j) (h.cross i j hij) _)
    (tag_comm (h.skew i j) (h.cross i j hij) _)).smul_left _

omit [Fintype T] in
theorem Exterior.sep_trans (h : Exterior U) (hij : i ≠ j) :
    Commute (link U t i)ᵀ (duoTag U w v j) := by
  have he := swap_trans (h.sep (t := t) (w := w) (v := v) hij)
  simpa only [duoTag,dagger,tag_t] using he

end Pulse

end Kondo
