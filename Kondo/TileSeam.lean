module

public import Kondo.TileGauge
public import Kondo.TileFace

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

theorem surface_size (m : ℕ) :
    ∑ x : Cube m, ∑ a : Axis × Bool, (if x a.1 = edge m a.2 then (1:ℝ) else 0) =
      6*((4*m+6:ℕ):ℝ)^2 := by
  rw [sum_comm]
  simp only [face,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Axis,Fintype.card_fin,
    Fintype.card_bool]
  norm_num

theorem inner (hl : 4*n+6=l*(4*m+6)) (d : Blocks l)
    {f : Cube n → Cube n → ℝ} (hf : ∀ i j, |f i j| ≤ 2) :
    let e := tiling hl
    |(∑ i : Cube m, ∑ a : Axis × Bool, gauge (e (d,i)) a.1 * f (e (d,i)) (step (e (d,i)) a))
      - eval (cubeJ m) (fun i j => f (e (d,i)) (e (d,j)))| ≤
        24*((4*m+6:ℕ):ℝ)^2 := by
  intro e
  rw [eval_cube,← sum_sub_distrib]
  conv_rhs => rw [show 24*((4*m+6:ℕ):ℝ)^2 = 4*(6*((4*m+6:ℕ):ℝ)^2) by ring,← surface_size,Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib,Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun a _ => ?_
  unfold e
  rw [tile_gauge hl]
  split
  · rw [← mul_sub,abs_mul,← Real.sqrt_sq_eq_abs,sq,gauge_sq,Real.sqrt_one,one_mul,mul_one]
    exact (abs_sub _ _).trans ((add_le_add (hf _ _) (hf _ _)).trans (by norm_num))
  · next hh => rw [through hl _ _ _ hh,sub_self,abs_zero,mul_zero]

theorem seam (hl : 4*n+6=l*(4*m+6)) {f : Cube n → Cube n → ℝ} (hf : ∀ i j, |f i j| ≤ 2) :
    |eval (cubeJ n) f - eval (hopping (tiling hl) (cubeJ m)) f| ≤
      (Fintype.card (Blocks l):ℝ)*(24*((4*m+6:ℕ):ℝ)^2) := by
  rw [eval_hopping,eval_cube,sum_over (tiling hl),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun d _ => inner hl d hf)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]

end Tiling

end Kondo
