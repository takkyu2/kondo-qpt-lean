module

public import Kondo.SignJump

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

def toggle (i : V) (b : Bool) : Whole (Bits V) (Bits V) :=
  jump (Fold.flip i) (fun s => if s i = b then 1 else 0)

theorem toggle_pos (i : V) (b : Bool) : Preserves (toggle i b) := by
  intro s t
  rw [toggle,jump_block]
  split_ifs
  · exact Choi.Good.one
  · exact Choi.Good.zero
  exact Choi.Good.zero

theorem toggle_move (i : V) (b : Bool) (X : ArrayM V) (s : Bits V) (z : Electron V) :
    (toggle i b *ᵥ unpackM X) (s,z) = if s i = b then X (Fold.flip i s) z.1 z.2 else 0 := by
  rw [toggle,jump_act]
  split <;> simp only [one_mulVec,zero_mulVec] <;> rfl

theorem up (o : V → ℕ) (hp : ∀ i, η i * η i = 1) (i : V) :
    iso (Sectors.relabel o hp) ((-η i) • atSite i raiseS) = toggle i true := by
  apply iso_eq
  intro v
  funext ⟨s,z⟩
  change unpackM (wave o η (_ *ᵥ v)) (s,z) = (toggle i true *ᵥ unpackM (wave o η v)) (s,z)
  rw [toggle_move]
  change wave o η _ s z.1 z.2 = _
  simp only [smul_mulVec,map_smul,Pi.smul_apply,wave_raise hp]
  split <;> simp [← mul_assoc,hp]

theorem down (o : V → ℕ) (hp : ∀ i, η i * η i = 1) (i : V) :
    iso (Sectors.relabel o hp) ((-η i) • atSite i raiseSᵀ) = toggle i false := by
  apply iso_eq
  intro v
  funext ⟨s,z⟩
  change unpackM (wave o η (_ *ᵥ v)) (s,z) = (toggle i false *ᵥ unpackM (wave o η v)) (s,z)
  rw [toggle_move]
  change wave o η _ s z.1 z.2 = _
  simp only [smul_mulVec,map_smul,Pi.smul_apply,wave_lower hp]
  cases he : s i <;> simp [← mul_assoc,hp]

end SpinSign

end Kondo
