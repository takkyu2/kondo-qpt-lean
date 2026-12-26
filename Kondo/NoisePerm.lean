module

public import Kondo.NoiseTags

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

theorem abs_perm {A B : List I} (h : A.Perm B) (hg : Skew G) : |G A| = |G B| := by
  induction h generalizing G with
  | nil => rfl
  | cons x _ ih => exact ih (hg.tail [x])
  | swap x y W => rw [hg.pair,abs_neg]
  | trans _ _ h₁ h₂ => exact (h₁ hg).trans (h₂ hg)

theorem sorted_bound (hc : ∀ x y, C y x = -C x y) (q : I → ℕ)
    (h : ∀ A : List I, A.Pairwise (fun i j => q i ≤ q j) → |pf C A| ≤ b^A.length) (A : List I) :
    |pf C A| ≤ b^A.length := by
  let f := fun x y => decide (q x ≤ q y)
  have hp := List.mergeSort_perm A f
  have hd := List.pairwise_mergeSort (le := f)
    (by simp [f]; grind) (by simp [f]; grind) A
  rw [← abs_perm hp (pf_skew hc),← hp.length_eq]
  exact h _ (by simpa [f] using hd)

end Noise

end Kondo
