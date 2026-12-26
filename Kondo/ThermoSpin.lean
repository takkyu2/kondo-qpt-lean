module

public import Kondo.ThermoSplit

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

theorem split_core (hk : RefKernel l r K) (he : ∀ i, η (r i) = -η (l i)) :
    Split (fun _ _ : Bool => iso (base h) (core K η)) := by
  have hx := split_field h hk he skew_X (f := 0) (Or.inl (by simp [Xspin,add_comm]))
  have hy := split_field h hk he skew_Y (f := 0) (Or.inr ⟨by simp [Mirror.Y,neg_sub],rfl⟩)
  simpa only [core,map_add,join_zero] using! hx.add hy

theorem split_bent (hk : RefKernel l r K) (he : ∀ i, η (r i) = -η (l i)) (f : V → ℝ) :
    Split (fun x y => iso (base h) (-bentSpin K η (joined h f x y))) := by
  have hr := split_field h (row_kernel h hk) he skew_z (f := 0) (Or.inl z_trans)
  have hl := split_field h (neg_lap h hk) he skew_z (f := f) (Or.inl z_trans)
  have hs := ((hl.scale (by norm_num : (0:ℝ) ≤ 1/2)).add
    (hr.scale (by norm_num : (0:ℝ) ≤ 1/2))).add
    ((split_core h hk he).scale (by norm_num : (0:ℝ) ≤ 1/8))
  simp only [join_zero] at hs
  convert hs using 1
  funext x y
  simp only [shifted hk.sym,map_neg,map_add,map_smul]
  module

theorem good_bent (hk : RefKernel l r K) (he : ∀ i, η (r i) = -η (l i))
    (ht : 0 < T) (f : V → ℝ) :
    Choi.Good (fun x y => iso (base h) (heat (bentSpin K η (joined h f x y)) T)) := by
  have hs := ((split_bent h hk he f).scale (one_div_pos.mpr ht).le).positive
  simpa only [heat,iso_exp,map_smul,map_neg,neg_div,neg_smul,smul_neg] using! hs

end Thermo

end Kondo
