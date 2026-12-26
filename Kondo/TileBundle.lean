module

public import Kondo.ThermoFree
public import Kondo.Tensor

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

open Thermo

variable {V W D : Type} [Fintype V] [Fintype W] [Fintype D] {e : D × V ≃ W}
  {o p : V → ℕ} {J : V → V → ℝ} {η : V → ℝ} {A B : Op V}
  {g u h T : ℝ} {m n l : ℕ}

def divide (e : D × V ≃ W) : Config W ≃ (D → Config V) where
  toFun x d i := x (e (d,i))
  invFun x t := x (e.symm t).1 (e.symm t).2
  left_inv x := by funext t; simp
  right_inv x := by funext d i; simp

def bundle (e : D × V ≃ W) (F : D → Op V) : Op W := Matrix.of fun x y =>
  ∏ d, F d (divide e x d) (divide e y d)

omit [Fintype V] [Fintype W] in
theorem entry (e : D × V ≃ W) (F : D → Op V) (x y : Config W) :
    bundle e F x y = ∏ d, F d (divide e x d) (divide e y d) := rfl

theorem bundle_one (e : D × V ≃ W) : bundle e (fun _ => 1) = 1 := by
  ext x y
  have he : (∀ d, divide e x d = divide e y d) ↔ x=y := by
    rw [← funext_iff,(divide e).injective.eq_iff]
  simp [entry,Matrix.one_apply,Finset.prod_ite_zero,he]

theorem bundle_mul (e : D × V ≃ W) (F G : D → Op V) :
    bundle e F * bundle e G = bundle e (fun d => F d * G d) := by
  ext x y
  simp only [Matrix.mul_apply,entry,← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum (κ:=fun _ => Config V)
    (fun d i => F d (divide e x d) i * G d i (divide e y d))]
  exact Equiv.sum_comp (divide e) (fun z => ∏ d, F d (divide e x d) (z d) * G d (z d) (divide e y d))

theorem bundle_trace (e : D × V ≃ W) (F : D → Op V) :
    trace (bundle e F) = ∏ d, trace (F d) := by
  simp only [trace,diag_apply,entry]
  rw [Fintype.prod_sum (κ:=fun _ => Config V) (fun d i => F d i i)]
  exact Equiv.sum_comp (divide e) (fun z => ∏ d, F d (z d) (z d))

omit [Fintype V] [Fintype W] in
theorem bundle_trans (e : D × V ≃ W) (F : D → Op V) :
    (bundle e F)ᵀ = bundle e (fun d => (F d)ᵀ) := rfl

theorem bundle_tensor (e : D × V ≃ W) (F : W → Atom) :
    bundle e (fun d => tensorOp (fun i => F (e (d,i)))) = tensorOp F := by
  ext x y
  rw [tensorOp_apply,← Equiv.prod_comp e,Fintype.prod_prod_type]
  rfl

end Tiling

end Kondo
