module

public import Kondo.NoiseProd

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick

variable {I J D V : Type} {C : I → I → ℝ} {G H : List I → ℝ}
  {p : J → I} {a : J → ℝ} {K : J → J → ℝ} {W : List J}
  {r s b m t : ℝ}

theorem inc {f d : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ d x) : f 0 ≤ f 1 := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) 1)
    (f := f) (f' := d) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => h x (interior_subset hx))
  exact hm ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one

theorem variation {f d e g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (hg : ∀ x, HasDerivAt g (e x) x) (h : ∀ x ∈ Set.Icc (0:ℝ) 1, |d x| ≤ e x) :
    |f 1-f 0| ≤ g 1-g 0 := by
  have ht := inc (f := fun x => g x + f x) (d := fun x => e x + d x)
    (fun x => (hg x).fun_add (hf x)) (fun x hx => by linarith only [(abs_le.mp (h x hx)).1])
  have hs := inc (f := fun x => g x - f x) (d := fun x => e x - d x)
    (fun x => (hg x).sub (hf x)) (fun x hx => sub_nonneg.mpr (le_trans (le_abs_self _) (h x hx)))
  rw [abs_le]
  constructor <;> linarith only [hs,ht]

end Noise

end Kondo
