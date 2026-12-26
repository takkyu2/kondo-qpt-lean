module

public import Kondo.Mass

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {w : Pattern V → ℝ}
  {J : V → V → ℝ} {z a : ℝ} {C : Table V}

theorem edge_charge (hs : ∀ i j, J i j = J j i) (hz : ∀ i, (∑ j, |J i j|) ≤ z)
    {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∑ i, ∑ j, |J i j / 2| * (f i + f j)) ≤ z * ∑ i, f i := by
  have ht : (∑ i, ∑ j, |J i j / 2| * f j) =
      ∑ i, ∑ j, |J i j / 2| * f i := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hs i j]
  simp only [mul_add,sum_add_distrib,ht]
  rw [← sum_add_distrib, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), ← Finset.sum_mul, ← sum_div, ← add_mul, add_halves]
  exact mul_le_mul_of_nonneg_right (hz i) (hf i)

theorem sum_links (hw : Factor w) (hs : ∀ i j, J i j = J j i)
    (hz : ∀ i, (∑ j, |J i j|) ≤ z)
    {f : V → ℝ} (hf : ∀ i, 0 ≤ f i)
    {X : V → V → Op V} (h : ∀ i j, gaugeSum w (X i j) ≤ f i + f j) :
    gaugeSum w (∑ i, ∑ j, (J i j / 2) • X i j) ≤ z * ∑ i, f i := by
  apply (gauge_sum hw.nn _ _).trans
  apply le_trans _ (edge_charge hs hz hf)
  refine sum_le_sum fun i _ => (gauge_sum hw.nn _ _).trans (sum_le_sum fun j _ => ?_)
  rw [gauge_scale]
  exact mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg _)

theorem sum_scoped (hw : Factor w) (hs : ∀ i j, J i j = J j i)
    (hz : ∀ i, (∑ j, |J i j|) ≤ z) (s : Finset V) (ha : 0 ≤ a)
    {X : V → V → Op V} (h : ∀ i j, i ∈ s ∨ j ∈ s → gaugeSum w (X i j) ≤ a)
    (h0 : ∀ i j, i ∉ s → j ∉ s → X i j = 0) :
    gaugeSum w (∑ i, ∑ j, (J i j / 2) • X i j) ≤ z * s.card * a := by
  let f (i : V) := if i ∈ s then a else 0
  have he : z * s.card * a = z * ∑ i, f i := by
    rw [mul_assoc]
    simp [f]
  rw [he]
  apply sum_links hw hs hz (f := f) (fun i => by unfold f; split; exacts [ha,le_rfl])
  intro i j
  by_cases hi : i ∈ s
  · apply (h _ _ (Or.inl hi)).trans
    unfold f
    rw [ite_eq_left hi]
    split <;> linarith
  by_cases hj : j ∈ s
  · simpa [f,hi,hj] using h i j (Or.inr hj)
  simp [f,hi,hj,h0 i j hi hj]

theorem residual_split (o : V → ℕ) (hs : ∀ i j, J i j = J j i) (C : Table V) (X : Op V) :
    residual o (dressed C (kinetic o J)) * X =
      ∑ i, ∑ j, (J i j / 2) • (residual o (dressed C (bond o i j)) * X) := by
  simp only [kinetic_bond o hs,dressed,dress_sum,dress_smul,residual,create_sum,create_smul,
    ← sum_sub_distrib, ← smul_sub,Finset.sum_mul,smul_mul_assoc]

end Kondo
