module

public import Kondo.GridMoney

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

def grid16 : (ZMod 16 × ZMod 16 × ZMod 16) ≃ Freq 16 where
  toFun u := ![u.1,u.2.1,u.2.2]
  invFun x := (x 0,x 1,x 2)
  left_inv := by rintro ⟨a,b,c⟩; rfl
  right_inv x := by funext i; fin_cases i <;> rfl

theorem fold16 (f : ZMod 16 → ℝ) (hf : ∀ i, f (-i) = f i) :
    ∑ i, f i = ∑ i ∈ range 9, (copies i : ℝ) * f i := by
  have h : ∑ i, f i = ∑ i ∈ range 16, f i := by
    rw [← Equiv.sum_comp (ZMod.finEquiv 16).toEquiv f,← Fin.sum_univ_eq_sum_range (fun i => f i) 16]
    exact sum_congr rfl (fun i _ => congrArg f (by fin_cases i <;> decide))
  rw [h]
  have h1 : f 15 = f 1 := by rw [show (15 : ZMod 16) = -1 by decide,hf]
  have h2 : f 14 = f 2 := by rw [show (14 : ZMod 16) = -2 by decide,hf]
  have h3 : f 13 = f 3 := by rw [show (13 : ZMod 16) = -3 by decide,hf]
  have h4 : f 12 = f 4 := by rw [show (12 : ZMod 16) = -4 by decide,hf]
  have h5 : f 11 = f 5 := by rw [show (11 : ZMod 16) = -5 by decide,hf]
  have h6 : f 10 = f 6 := by rw [show (10 : ZMod 16) = -6 by decide,hf]
  have h7 : f 9 = f 7 := by rw [show (9 : ZMod 16) = -7 by decide,hf]
  norm_num [sum_range_succ,copies,h1,h2,h3,h4,h5,h6,h7]
  ring

theorem cosN_neg (i : ZMod 16) (j : ℕ) : cosN (-i) j = cosN i j := by
  simp [cosN]

end Grid

end Kondo
