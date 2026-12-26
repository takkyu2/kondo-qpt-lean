module

public import Kondo.MatchBox
public import Kondo.SelfLower

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Dimer

open Mirror

variable {V : Type} [Fintype V] {K : V → V → ℝ} {η : V → ℝ} {σ : V → V}
  {a b s w : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

open Conduct

theorem mass_floor {D : Type} [Fintype D] {J : V → V → ℝ} {f : V → D → V}
    (hs : Shell J f) (hk : ∀ i j, 0 ≤ K i j) (he : ∀ x e, a ≤ K (f x e) x) :
    (Fintype.card V:ℝ)*Fintype.card D*a ≤ offMass K := by
  have hh (x : V) : (Fintype.card D:ℝ)*a ≤ ∑ j, if x = j then 0 else K j x := by
    have hf (j : V) : 0 ≤ if x = j then 0 else K j x := by split; exact le_rfl; exact hk _ _
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image (f x)))
      (fun j _ _ => hf j))
    rw [sum_image (hs.simple x).injOn]
    simp only [show ∀ e, x ≠ f x e from fun e => Ne.symm (hs.ne x e),↓reduceIte]
    simpa using sum_le_sum (s := univ) fun e _ => he x e
  rw [mul_assoc]
  simpa [offMass] using sum_le_sum (s := univ) fun i _ => hh i

theorem honey_self (n : ℕ) (hd : 0 < a) (hu : a ≤ 1/10000) (x : Honey n) :
    0.072 ≤ freeK (honeyJ n) a x x := by
  apply le_trans _ (self_from_moment honey_symm hd (a := 1.733) (by norm_num)
    x (by rw [honey_sq]; norm_num))
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  linarith [Real.pi_gt_three]

theorem cube_self (m : ℕ) (hd : 0 < a) (hu : a ≤ 1/10000) (x : Cube m) :
    0.051 ≤ freeK (cubeJ m) a x x := by
  apply le_trans _ (self_from_moment cube_symm hd (a := 2.45) (by norm_num)
    x (by rw [cube_sq]; norm_num))
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  linarith [Real.pi_gt_three]

end Dimer

end Kondo
