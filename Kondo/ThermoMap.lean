module

public import Kondo.KronHeat
public import Kondo.Deform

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

def base := (mirrorMap h).trans (flatten (Config W))

theorem map_left {F : V → Op V} {A B : W → Op W} (hf : Mapped h F A B) (i : W) :
    iso (base h) (F (l i)) = A i ⊗ₖ (1 : Op W) := by
  apply conjugate_eq (mirrorMap h)
  intro x
  rw [(hf x i).1,action,transpose_one,mul_one]

theorem map_right {F : V → Op V} {A B : W → Op W} (hf : Mapped h F A B) (i : W) :
    iso (base h) (F (r i)) = (1 : Op W) ⊗ₖ (B i)ᵀ := by
  apply conjugate_eq (mirrorMap h)
  intro x
  rw [(hf x i).2,action,transpose_transpose,one_mul]

theorem fields_t (he : ∀ i, η (r i) = -η (l i)) (hz : skew Z) (f : V → ℝ)
    (ht : Zᵀ = Z ∨ Zᵀ = -Z) :
    Mapped h (fun i => (component η f Z i)ᵀ)
      (fun i => (component (η ∘ l) (f ∘ l) Z i)ᵀ)
      (fun i => (component (η ∘ l) (f ∘ r) Z i)ᵀ) := by
  have hz' : skew Zᵀ := by
    rcases ht with ht|ht
    · rwa [ht]
    rw [ht,skew,transpose_neg,neg_mul,hz,neg_neg,mul_neg,neg_neg]
  simpa only [component,transpose_sub,transpose_smul,lift_transpose,transpose_one]
    using! (fields h he hz' f)

end Thermo

end Kondo
