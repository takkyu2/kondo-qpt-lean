module

public import Kondo.Cut

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V D : Type} [Fintype D]

theorem bonds_bipartite (f : V → D → V) (w : V → D → ℝ) (η : V → ℝ)
    (hu : ∀ i, η i * η i = 1) (hf : ∀ i a, η (f i a) = -η i) :
    bipartite (bonds f w) η := by
  refine ⟨hu, ?_⟩
  intro i j h
  by_cases he : ∃ a, f i a = j
  · obtain ⟨a, rfl⟩ := he
    rw [hf, neg_neg]
  · push Not at he
    simp [bonds, he] at h

theorem honey_bip (L : ℕ) : bipartite (honeyJ L) honeyColor := by
  apply bonds_bipartite _ _ _ _ honey_bipartite
  intro i
  unfold honeyColor
  split <;> norm_num

theorem cube_bip (m : ℕ) : bipartite (cubeJ m) cubeColor := by
  apply bonds_bipartite _ _ _ _ cube_bipartite
  intro i
  unfold cubeColor
  rw [← prod_mul_distrib]
  exact prod_eq_one fun b _ => phase2 _

theorem honey_edge (L : ℕ) (d : ℝ) (hd : 0 < d) (x : Honey L) (a : Fin 3) :
    0 < bubbleK (honeyJ L) d x (honeyStep x a) := by
  have he : honeyJ L x (honeyStep x a) = 1 := bonds_at _ _ x (honey_inj x) a
  have h := cutoff_kernel honey_symm (honey_bip L) hd
  rw [h.1, honey_bipartite, mul_neg, (honey_bip L).1, neg_neg, one_mul]
  exact h.2.2.1 _ _ (by simp [he])

theorem cube_edge (m : ℕ) (d : ℝ) (hd : 0 < d) (x : Cube m) (a : Axis × Bool) :
    0 < bubbleK (cubeJ m) d x (step x a) := by
  have he : cubeJ m x (step x a) ≠ 0 := by
    rw [edgeSign]
    exact left_ne_zero_of_mul (show gauge x a.1 * gauge x a.1 ≠ 0 by rw [gauge_sq]; exact one_ne_zero)
  have h := cutoff_kernel cube_symm (cube_bip m) hd
  rw [h.1, cube_bipartite, mul_neg, (cube_bip m).1, neg_neg, one_mul]
  exact h.2.2.1 _ _ he

end Kondo
