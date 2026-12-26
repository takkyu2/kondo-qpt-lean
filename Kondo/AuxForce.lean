module

public import Kondo.AuxSpin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

open Resp

namespace Levels

variable (L : Levels A) (w : Weights (Config V))

theorem skew_bound (ho : Function.Injective o) {D : Op V}
    (hd : Cap D b) (hs : Dᵀ = -D) (hc : ∀ i t, D * c o i t = c o i t * D)
    (t : Bool) :
    Bound (L.cols w (fun i => D * c o i t)) b := by
  have hct (i : V) : Dᵀ * (c o i t)ᵀ = (c o i t)ᵀ * Dᵀ := by
    simpa only [transpose_mul] using congrArg Matrix.transpose (hc i t).symm
  have hx (i : V) : D * (c o i t)ᵀ = (c o i t)ᵀ * D := by
    simpa only [hs,neg_mul,mul_neg,neg_inj] using hct i
  have h (i j : V) : anti (D * c o i t)ᵀ (D * c o j t) =
      Dᵀ * D * (if i = j then 1 else 0) := by
    rw [normal_pair (by rw [hs,mul_neg,neg_mul]) (hx i) (hct i)
      (by rw [hs,neg_mul,mul_neg,hc]),electrons_anti ho]
  refine L.bound_orth w hd.1 ?_ ?_
  · intro i
    rw [h,ite_eq_left rfl,mul_one]
    exact hd.state ⟨L.avg_one _,L.avg_trans _,L.avg_pos _⟩
  intro i j hij
  rw [h,ite_eq_right hij,mul_zero]

theorem aux_bound (ho : Function.Injective o) (h : Extra o η B b) (j : V) (t : Bool)
    {k : ℝ} (h0 : Bound (L.cols w (spinSource (H o J g u) o g u j t)) k) :
    Bound (L.cols w (spinSource (H o J g u + B) o g u j t)) (k+b) := by
  have he : spinSource (H o J g u + B) o g u j t = fun i =>
      spinSource (H o J g u) o g u j t i + comm (atSite j locZ) B * c o i t := by
    ext i : 1
    rw [spinSource,spinSource,comm_addR,add_mul,add_assoc]
  rw [he,cols_add]
  exact h0.add (L.skew_bound w ho (h.bound j) (h.spin_skew j) (h.spin_idle j) t)

end Levels

end Kondo
