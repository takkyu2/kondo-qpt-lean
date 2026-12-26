module

public import Kondo.TrailSeam

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

open Polymer
variable {f : V → ℝ}

theorem weight_total (m : Mild o J g u a) (f : V → ℝ) :
    (∑ x, rate J a f x) ≤ 4 * ∑ i, |f i| := by
  have hs (i : V) : ∑ p, factor J a i p ≤ 1 := by
    refine le_trans (sum_le_sum ?_) (expense m i)
    intro p _
    have hh : 1 ≤ (region i p).card := card_pos.mpr
      ⟨i,mem_union_left _ (root_extent _ _)⟩
    exact le_mul_of_one_le_right (factor_nn J m.pos.le i p) (by exact_mod_cast hh)
  rw [Fintype.sum_prod_type]
  change (∑ l : Label V, ∑ p, |f l.1| * factor J a l.1 p) ≤ _
  rw [label_sum (fun i => ∑ p, |f i| * factor J a i p)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (abs_nonneg _) (hs i)

theorem empty_cost {T D : Type} [DecidableEq T] [DecidableEq D] [Fintype T] [Fintype D]
    (F : Cloud T D V) {o : T → ℕ} (ho : Function.Injective o)
    {w : T → ℝ} {q : Branch T D → ℝ} (d : Dilute F.mask (F.charge w) q)
    (v : Config V → ℝ) :
    size (pack (branchTerm o F.path w) univ *ᵥ v) ≤
      Real.exp (3 * ∑ x, q x) * size ((1 : Op V) *ᵥ v) := by
  have h := (erase_many (F.pieces ho w) d (empty_subset univ) v).1
  have hz : pack (branchTerm o F.path w) ∅ = 1 := by simp [pack,branch_zero]
  rwa [hz,sdiff_empty] at h

theorem free_center (m : Mild o J g u a) (hf : faint f) :
    Below (slabCenter o (H o J g u) a f) (Real.exp (12 * ∑ i, |f i|) • 1) := by
  let F := system m
  let w := (1/4:ℝ) • strengths f
  let X := branchTerm (ordering (Label V)) F.path w
  have he : pack X univ = slabCenter o (H o J g u) a f := by
    unfold X
    rw [F.assembled,slab_assemble _ _ m.pos]
    change assemble _ (Polymer.total (profile o J g u a)) _ = _
    rw [profile_sum _ m.sym]
  have ht : (pack X univ)ᵀ = pack X univ := by unfold X; rw [F.assembled,assemble_sym]
  rw [← he]
  apply Relative.order _ (Real.exp_pos _).le min_id transpose_one ht
  intro v
  have h := empty_cost F (ordering_injective _) (dilute m hf) v
  exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (by linarith [weight_total m f,show 0 ≤ ∑ i, |f i| from sum_nonneg fun i _ => abs_nonneg _]))
    (nonneg _))

end Growth

end Kondo
