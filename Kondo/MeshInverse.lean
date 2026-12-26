module

public import Kondo.MeshModal
public import Kondo.RowPole
public import Kondo.CubeQ

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open DOS
variable {m : ℕ}

theorem to_free {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ}
    (E : Levels (oneBody J)) : FreeModes J E.U E.e := by
  refine ⟨?_,?_,?_⟩
  · ext i j
    simp only [Matrix.mul_apply,transpose_apply,orth_cols,Matrix.one_apply]
    split <;> simp_all
  · ext i j
    simp only [Matrix.mul_apply,transpose_apply,orth_rows,Matrix.one_apply]
    split <;> simp_all
  rw [E.eigen]
  exact congrArg (fun d => E.U * @Matrix.diagonal V ℝ d _ E.e) (Subsingleton.elim _ _)

theorem cube_inverse_bound (E : Levels (oneBody (cubeJ m))) (x : Cube m)
    {s : ℝ} (hs : 0 < s) : qRow s E.e (E.U x) ≤ 4/3 := by
  have hm : FreeModes (cubeJ m) E.U E.e := to_free E
  rw [qRow_eq hm cube_symm hs]
  exact cube_q x hs

theorem no_zero (E : Levels (oneBody (cubeJ m))) (k : Cube m) : E.e k ≠ 0 := by
  intro hk
  have h (x : Cube m) : E.U x k = 0 := by
    by_contra hn
    have hs : 0 < |E.U x k|/2 := half_pos (abs_pos.mpr hn)
    have he := cube_inverse_bound E x hs
    unfold qRow at he
    have hb := (single_le_sum (fun j _ => by positivity) (mem_univ k)).trans he
    rw [hk,zero_pow (by decide : 2≠0),add_zero,inv_mul_le_iff₀ (by positivity),div_pow,sq_abs] at hb
    nlinarith [sq_pos_of_ne_zero hn]
  have hh := orth_cols E k k
  simp [h] at hh

theorem inverse_cost (E : Levels (oneBody (cubeJ m))) (x : Cube m) :
    ∑ k, (E.e k ^ 2)⁻¹ * E.U x k ^ 2 ≤ 8/3 := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun j => |E.e j|) ⟨x,mem_univ _⟩
  have hh := cube_inverse_bound E x (abs_pos.mpr (no_zero E i))
  refine (le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))).trans_eq
    (by norm_num)
  rw [qRow,Finset.mul_sum]
  apply sum_le_sum
  intro k _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hk := sq_pos_of_ne_zero (no_zero E k)
  have hv := pow_le_pow_left₀ (abs_nonneg _) (hi k (mem_univ _)) 2
  rw [sq_abs,sq_abs] at hv
  rw [sq_abs,← one_div,← div_eq_mul_inv,div_le_div_iff₀ hk (by positivity)]
  linarith only [hv]

end Mesh

end Kondo
