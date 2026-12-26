module

public import Kondo.CeilKernel
public import Kondo.CeilPin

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

/-- Only one-propagator information is needed to construct the two resolvents. -/
structure Raw (π : X → V) (H : Matrix X X ℝ) (j h δ β r : ℝ) : Prop where
  rp : 0 < r
  jp : 0 ≤ j
  hp : 0 ≤ h
  dp : 0 < δ
  bp : 0 ≤ β
  symm : Hᵀ = H
  nn : ∀ x y, 0 ≤ H x y
  row : ∀ x, 24*j*(∑ y, H x y) ≤ 1/2
  pin : ∀ x i, ∑ y ∈ slots π i, H x y ≤ β
  pin_cost : 48*j*β ≤ δ
  sq : ∀ x, ∑ y, H x y ^ 2 ≤ β
  small : ∀ i, 2 * (slots π i).card * (h + 24*j*r^2) ≤ min 1 δ / 16
  loop : ∀ i, 576 * j^2 * (slots π i).card * β ≤ 1/32

theorem Raw.stable_sq (w : Raw π H j h δ β r) :
    ∃ K D, Stable (⟨j,h,δ,H,K,D⟩ : Rates X V) π r ∧
      ∀ x, ∑ y, K x y ^ 2 ≤ 4*β := by
  obtain ⟨K,hs,hn,hk,hq⟩ := chain_kernel w.nn w.jp w.row w.symm w.bp w.sq
  have hr (i : V) : ∑ l, visits π j K i l ≤ 1/32 :=
    (visits_row π j hs hq i).trans (w.loop i)
  obtain ⟨D,hd,h1,h2,hc⟩ := matrix_charge (visits_nn π j hn) hr
  refine ⟨K,D,⟨w.rp,w.jp,w.hp,w.dp,w.nn,hn,hd,h1,w.row,hk,fun x i => ?_,
    fun i => ?_,fun i => ?_,fun B i => ?_⟩,hq⟩
  · refine (mul_le_mul_of_nonneg_left (row_pin π hd h2 w.bp w.pin x i)
      (mul_nonneg (by norm_num) w.jp)).trans ?_
    linarith only [w.pin_cost]
  · simpa only [baseCost,sum_const,nsmul_eq_mul,mul_assoc] using w.small i
  · have he := visits_apply π j K i (fun _ => 1)
    simp only [mul_one] at he
    exact he.symm.trans_le ((hr i).trans (by norm_num))
  · have hh := charge_cost hr hc w.dp.le B i
    rw [visits_apply] at hh
    exact hh

theorem Raw.stable (w : Raw π H j h δ β r) :
    ∃ K D, Stable (⟨j,h,δ,H,K,D⟩ : Rates X V) π r := by
  obtain ⟨K,D,hk,_⟩ := w.stable_sq
  exact ⟨K,D,hk⟩

end Gas

end Kondo
