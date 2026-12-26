module

public import Kondo.SlabSlope

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

open Filter Topology
open scoped Matrix.Norms.Elementwise

theorem Cap.sup_norm (h : Cap A a) : ‖A‖ ≤ a := by
  apply (Matrix.norm_le_iff h.1).mpr
  intro i j
  have hs := h.2 (Pi.single j 1)
  have he : size (Pi.single j (1:ℝ)) = 1 := by
    simp [size,Pi.single_apply]
  rw [he,mul_one,Matrix.mulVec_single] at hs
  simp only [MulOpposite.op_one,one_smul] at hs
  apply le_trans _ hs
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (nonneg _)
  rw [sq_abs,size_sq]
  exact single_le_sum (f := fun k => (A.col j k)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

variable {X : ℕ → Op V} {x : ℕ → ℝ}

theorem Cap.summable (h : ∀ n, Cap (X n) (x n)) (hs : Summable x) : Summable X :=
  Summable.of_norm_bounded hs (fun n => (h n).sup_norm)

theorem Cap.series (h : ∀ n, Cap (X n) (x n)) (hX : HasSum X A) (hx : HasSum x a) :
    Cap A a := by
  refine ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds hx
    (fun S => (Cap.sum S fun n _ => h n).1),fun v => ?_⟩
  have hc : Continuous (fun M : Op V => size (M *ᵥ v)) := by
    simp only [size,mulVec,dotProduct]
    fun_prop
  exact le_of_tendsto_of_tendsto' (hc.continuousAt.tendsto.comp hX) (hx.mul_const (size v))
    (fun S => (Cap.sum S fun n _ => h n).2 v)

theorem Cap.tsum (h : ∀ n, Cap (X n) (x n)) (hx : HasSum x a) :
    Cap (∑' n, X n) a :=
  Cap.series h (Cap.summable h hx.summable).hasSum hx

end Kondo
