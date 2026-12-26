module

public import Kondo.CeilSpin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {X V : Type} [Fintype X] [Fintype V] {π : X → V} {H K : Matrix X X ℝ}
   {D : Matrix V V ℝ} {j h δ β r : ℝ}

def visits (π : X → V) (j : ℝ) (K : Matrix X X ℝ) : Matrix V V ℝ :=
  Matrix.of fun i l => 144 * j^2 * ∑ x ∈ slots π i, ∑ z ∈ slots π l, K x z * K z x

omit [Fintype V] in
theorem visits_nn (π : X → V) (j : ℝ) (hk : ∀ x y, 0 ≤ K x y) (i l : V) :
    0 ≤ visits π j K i l :=
  mul_nonneg (by positivity) (sum_nonneg fun x _ => sum_nonneg fun z _ =>
    mul_nonneg (hk x z) (hk z x))

theorem sum_slots (π : X → V) (f : X → ℝ) :
    ∑ i, ∑ x ∈ slots π i, f x = ∑ x, f x := sum_fiberwise univ π f

theorem visits_apply (π : X → V) (j : ℝ) (K : Matrix X X ℝ) (i : V) (t : V → ℝ) :
    (∑ l, visits π j K i l * t l) =
      144 * j^2 * ∑ x ∈ slots π i, path π K K t x x := by
  simp only [visits,Matrix.of_apply,mul_assoc (144*j^2),← Finset.mul_sum]
  refine congrArg (fun a : ℝ => 144*j^2 * a) ?_
  simp only [Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  unfold path
  rw [← sum_slots π (fun z => K x z * (t (π z) * K z x))]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z hz => ?_
  rw [(mem_slots _).mp hz]
  ring

theorem visits_row (π : X → V) (j : ℝ) (hs : Kᵀ = K)
    (hk : ∀ x, ∑ z, K x z^2 ≤ 4*β) (i : V) :
    ∑ l, visits π j K i l ≤ 576 * j^2 * (slots π i).card * β := by
  have he := visits_apply π j K i (fun _ => 1)
  simp only [mul_one] at he
  rw [he]
  have h : ∀ x z, K z x = K x z := fun x z => congrFun (congrFun hs x) z
  calc
    _ ≤ 144*j^2*∑ _x ∈ slots π i, 4*β := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
      refine le_trans ?_ (hk x)
      exact sum_le_sum fun z _ => by rw [one_mul,h x z,sq]
    _ = _ := by rw [sum_const,nsmul_eq_mul];ring

end Gas

end Kondo
