module

public import Kondo.SpinMirror
public import Kondo.Duo
public import Kondo.MaxMix
public import Kondo.PolarCopy

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Dimer

open Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V} {a b : ℝ}
  (h : Function.Bijective (Sum.elim l r))

def piece (a b : ℝ) := a • E 4 4 + b • E 5 5

def arm (D : Atom) (s : Bool) (A : Atom) := if s then D * A else A * D

theorem norm_piece (hc : a^2+b^2 = 1) : pair (piece a b) (piece a b) = 1 := by
  simp +decide [piece,pair,transpose_add,transpose_smul,add_mul,mul_add,
    E_mul,trace_smul,E_trace]
  linarith

theorem mean_piece (a b : ℝ) (s : Bool) :
    pair (arm (piece a b) s locZ) (piece a b) = (a^2-b^2)/2 ∧
    pair (arm (piece a b) s raiseS) (piece a b) = 0 ∧
    pair (arm (piece a b) s raiseSᵀ) (piece a b) = 0 := by
  cases s <;> simp +decide [arm,piece,pair,raiseS,z_diag,transpose_add,transpose_smul,
    transpose_sub,add_mul,mul_add,sub_mul,mul_sub,E_mul,trace_smul,E_trace] <;> ring

theorem paired_piece (hc : a^2+b^2 = 1) :
    pair (locZ * piece a b) (piece a b * locZ) = 1/4 ∧
    pair (raiseS * piece a b) (piece a b * raiseS) = a*b ∧
    pair (raiseSᵀ * piece a b) (piece a b * raiseSᵀ) = a*b := by
  simp +decide [piece,pair,raiseS,z_diag,transpose_add,transpose_smul,
    add_mul,mul_add,sub_mul,mul_sub,E_mul,trace_smul,E_trace]
  constructor <;> linarith

end Dimer

end Kondo
