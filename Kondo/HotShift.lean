module

public import Kondo.Rotate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Hot



variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X Y B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m n : ℕ}
  {S R : Finset V} {i j : V}

def slide (d a : Orb) : Orb := ⟨(d.val ^^^ a.val)%8, Nat.mod_lt _ (by decide)⟩

theorem slide_invol : ∀ d a, slide d (slide d a) = a := by decide +kernel

theorem slide_comm : ∀ d a, slide d a = slide a d := by decide +kernel

theorem slide_color : ∀ d a, (bit a ^^ bit (slide d a)) = bit d := by decide +kernel

def shift (d : Orb) : Equiv.Perm Orb :=
  ⟨slide d, slide d,slide_invol d,slide_invol d⟩

abbrev Signs := Orb → Bool

def toggle (a : Orb) (σ : Signs) : Signs := fun b => if b = a then !(σ b) else σ b

theorem toggle_twice (a : Orb) (σ : Signs) : toggle a (toggle a σ) = σ := by
  funext b
  by_cases h : b = a <;> simp [toggle,h]

theorem signs_orthogonal (a b : Orb) :
    ∑ σ : Signs, signBit (σ a) * signBit (σ b) =
      if a = b then (Fintype.card Signs : ℝ) else 0 := by
  split
  · rename_i h
    subst b
    simp [sign_square]
  rename_i h
  let e : Equiv.Perm Signs := ⟨toggle a,toggle a,toggle_twice a,toggle_twice a⟩
  have hh (σ : Signs) : signBit (e σ a) * signBit (e σ b) =
      -(signBit (σ a) * signBit (σ b)) := by
    have he : signBit (!(σ a)) = -signBit (σ a) := by cases σ a <;> simp
    simp [e,toggle,Ne.symm h,he]
  have ht := Equiv.sum_comp e (fun σ => signBit (σ a) * signBit (σ b))
  simp only [hh,sum_neg_distrib] at ht
  linarith

end Hot

end Kondo
