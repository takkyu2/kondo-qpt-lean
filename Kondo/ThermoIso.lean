module

public import Kondo.ThermoBlocks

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

theorem score_iso (hk : RefKernel l r K)
    {F : V → Op V} {A B : W → Op W} (hf : Mapped h F A B)
    (ht : Mapped h (fun i => (F i)ᵀ) (fun i => (A i)ᵀ) (fun i => (B i)ᵀ))
    (hb : Mirror.usual B) :
    let D := fun i j => K (l i) (l j)
    let C := fun i j => K (l i) (r j)
    iso (base h) (score K F) =
      (across C (fun i => (A i)ᵀ) (fun i => (B i)ᵀ) + across C A B) +
      drift (score D A) (score D B) := by
  dsimp only
  simp only [score,map_sum,map_smul,map_mul]
  rw [divide h]
  conv_lhs =>
    lhs
    arg 2
    ext i
    rw [divide h]
  conv_lhs =>
    rhs
    arg 2
    ext i
    rw [divide h]
  simp only [map_left h ht,map_right h ht,map_left h hf,map_right h hf,
    ← mul_kronecker_mul,transpose_transpose,mul_one,one_mul,sum_add_distrib,hk.same]
  rw [within_l,within_r _ B hb]
  have he :
      (∑ i, ∑ j, K (r i) (l j) • (A j ⊗ₖ B i)) = across (fun i j => K (l i) (r j)) A B := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hk.sym (r j)]
  rw [he]
  unfold across drift score
  abel

end Thermo

end Kondo
