module

public import Kondo.HPieces

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

variable {S : Finset V} {z : ℝ}

namespace LocalCost

def hits (S : Finset V) (i : V) (r : ℝ) : ℝ := if i ∈ S then |r| else 0

omit [Fintype V] in
theorem hits_nn (S : Finset V) (i : V) (r : ℝ) : 0 ≤ hits S i r := by
  unfold hits
  split <;> positivity

theorem hit_cost (S : Finset V) (hj : ∀ i j, J i j = J j i)
    (hz : ∀ i, ∑ j, |J i j| ≤ z) :
    ∑ i, ∑ j, (hits S i (J i j) + hits S j (J i j)) ≤ 2*z*S.card := by
  have hv : (∑ i, ∑ j, hits S i (J i j)) ≤ S.card*z := by
    have he : (∑ i, ∑ j, hits S i (J i j)) = ∑ i ∈ S, ∑ j, |J i j| := by
      rw [← sum_filter_of_ne (p := fun i => i ∈ S)
        (by intro i _ h; by_contra hn; simp [hits,hn] at h)]
      simp only [filter_mem_eq_inter,univ_inter]
      exact sum_congr rfl fun i hi => sum_congr rfl fun j _ => by simp [hits,hi]
    rw [he]
    exact sum_le_card_nsmul _ _ z (fun i _ => hz i) |>.trans_eq (nsmul_eq_mul _ _)
  have he : (∑ i, ∑ j, hits S j (J i j)) = (∑ i, ∑ j, hits S i (J i j)) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hj j i]
  simp only [sum_add_distrib,he]
  linarith

omit [Fintype V] in
theorem joined {i j : V} (h : ¬ Disjoint S {i,j}) : (S ∪ {i,j}).card ≤ S.card+1 := by
  have hh : i ∈ S ∨ j ∈ S := by
    by_contra! hn
    exact h (by simp [hn.1,hn.2])
  rcases hh with hi|hj
  · have he : S ∪ {i,j} = insert j S := by ext; simp; grind
    rw [he]
    exact card_insert_le _ _
  · have he : S ∪ {i,j} = insert i S := by ext; simp; grind
    rw [he]
    exact card_insert_le _ _

theorem hopping (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) (hz : 0 ≤ z) (hr : ∀ i, ∑ j, |J i j| ≤ z) :
    LocalCost o (kinetic o J) (2*z) := by
  refine ⟨by positivity,fun S X a hx hc F b hb hf => ?_⟩
  have ha := hc.1
  have hw (i j : V) :
      Cap (F (comm ((J i j / 2) • bond o i j) X))
        (b * (2 * (hits S i (J i j) + hits S j (J i j)) * a)) := by
    have hn := hits_nn S i (J i j)
    have hm := hits_nn S j (J i j)
    rw [comm_smul,map_smul]
    by_cases hdj : Disjoint S {i,j}
    · rw [hx.vanish (inside_bond ho _ _) hdj,map_zero,smul_zero]
      exact Cap.zero.mono (by positivity)
    by_cases he : i = j
    · subst j
      simp [hd,hits,Cap.zero]
    have ht : |J i j| ≤ hits S i (J i j) + hits S j (J i j) := by
      by_cases hi : i ∈ S
      · rw [show hits S i (J i j) = |J i j| by simp [hits,hi]]
        exact le_add_of_nonneg_right hm
      have hh : j ∈ S := by by_contra h; exact hdj (by simp [hi,h])
      simp [hits,hi,hh]
    have h0 := hf _ _ _ (joined hdj) ((Confined.bond_term o i j).bracket hx)
      ((cap_bond ho he).commutator hc)
    refine (h0.scale (J i j / 2)).mono ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ = b * (2 * |J i j| * a) := by ring
      _ ≤ _ := by gcongr
  rw [kinetic_bond o hj]
  simp only [comm_sum,map_sum]
  refine (Cap.sum univ fun i _ => Cap.sum univ fun j _ => hw i j).mono ?_
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  rw [mul_assoc 2 (2*z) (S.card : ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hit_cost S hj hr) (by norm_num)) ha) hb

end LocalCost

end Kondo
