module

public import Kondo.DimLocal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Dimer

open Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V} {a b : ℝ}
  (h : Function.Bijective (Sum.elim l r))

variable {D : Atom} {i j : W}

def unitCell (D : Atom) (i : W) (A : Atom) : Op W :=
  tensorOp (Function.update (fun _ => D) i A)

theorem factor (A B : W → Atom) : pair (tensorOp A) (tensorOp B) = ∏ k, pair (A k) (B k) := by
  rw [pair,tensorOp_trans,tensorOp_mul,tensor_trace]
  rfl

theorem pair_cell (hD : pair D D = 1) (i : W) (A B : Atom) :
    pair (unitCell D i A) (unitCell D i B) = pair A B := by
  rw [unitCell,unitCell,factor,prod_eq_single i]
  · simp
  · intro j _ hn; simp [hn,hD]
  simp

theorem pair_split (hD : pair D D = 1) (hij : i ≠ j) (A B : Atom) :
    pair (unitCell D i A) (unitCell D j B) = pair A D * pair B D := by
  rw [unitCell,unitCell,factor,← mul_prod_erase _ _ (mem_univ i),prod_eq_single j]
  · simp [hij,Ne.symm hij,Mirror.pair_comm D B]
  · intro k hk hn; simp [hn,(mem_erase.mp hk).1,hD]
  simp [Ne.symm hij]

def vector (D : Atom) : Config V → ℝ := (mirrorMap h).symm (tensorOp (fun _ => D))

theorem norm_vector (hD : pair D D = 1) : vector h D ⬝ᵥ vector h D = 1 := by
  rw [← maps_pair h,vector,LinearEquiv.apply_symm_apply,factor]
  simp [hD]

theorem trial (hD : pair D D = 1) : State (expect (vector h D)) := by
  apply expect_state
  intro hz
  have hn := norm_vector h hD
  rw [hz,zero_dotProduct] at hn
  exact zero_ne_one hn

end Dimer

end Kondo
