module

public import Kondo.SignField
public import Kondo.SignMask

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace SpinSign

open Choi Fold Sectors

variable {V S I : Type} [Fintype V] [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
  {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u T x : ℝ}

theorem canonical (o : V → ℕ) (hp : ∀ i, η i * η i = 1) :
    iso (Sectors.relabel o hp) (selectQ V true) = onDiag (fun _ => mask V) := by
  apply iso_eq
  intro v
  funext ⟨s,a,b⟩
  change wave o η (selectQ V true *ᵥ v) s a b =
    (_ *ᵥ unpackM (wave o η v)) (s,a,b)
  rw [onDiag_jump,jump_act,mask_entry,Matrix.mulVec_diagonal]
  simp only [selectQ,↓reduceIte,chargeZero,Matrix.mulVec_diagonal,wave_entry,net_index]
  change _ = _ * wave o η v s a b
  rw [wave_entry,mul_left_comm]

theorem selected (o : V → ℕ) (hp : ∀ i, η i * η i = 1) (c : Bool) :
    Preserves (iso (Sectors.relabel o hp) (selectQ V c)) := by
  cases c
  · simp only [selectQ,Bool.false_eq_true,↓reduceIte,map_one]
    exact identity
  rw [canonical]
  intro s t
  rw [block_diag]
  split
  · exact mask_good V
  exact Choi.Good.zero


end SpinSign

end Kondo
