module

public import Kondo.GramBudget

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse



variable {V T : Type} [Fintype V] [Fintype T] {o : T → ℕ}
  {A : Op V} {C : T → Op V} {t k d : ℝ} {i j : T}

def linearGram (A : Op V) (C : T → Op V) (o : T → ℕ) (t : ℝ) (w : T → ℝ) :=
  ∑ i, w i • oneGram A C o t i

def quadraticGram (A : Op V) (C : T → Op V) (o : T → ℕ) (t : ℝ) (w : T → ℝ) :=
  (1/2:ℝ) • ∑ i, ∑ j, (w i*w j) • twoGram A C o t i j

theorem gram_budget (D : T → T → ℝ) (hD : ∀ i j, D i j = D j i)
    (hn : ∀ i j, 0 ≤ D i j) (h : ∀ i, ∑ j, D i j ≤ 8) (w : T → ℝ)
    (hd : ∀ i j, Cap (twoGram A C o t i j - oneGram A C o t i * oneGram A C o t j)
      (4*t^4 * D i j)) :
    Cap (quadraticGram A C o t w - (1/2:ℝ) • (linearGram A C o t w)^2)
      (16*t^4*∑ i, (w i)^2) := by
  let G := oneGram A C o t
  have he : (linearGram A C o t w)^2 = ∑ i, ∑ j, (w i*w j) • (G i * G j) := by
    rw [sq,linearGram,Finset.sum_mul]
    simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,G,mul_comm (w _) (w _)]
  rw [quadraticGram,he,← smul_sub,← sum_sub_distrib]
  simp only [← sum_sub_distrib,← smul_sub,G]
  have hc (i j : T) := (hd i j).scale (w i*w j)
  apply ((Cap.sum univ (fun i _ => Cap.sum univ (fun j _ => hc i j))).scale (1/2)).mono
  simp only [mul_left_comm (|_ * _| : ℝ) (4*t^4),← Finset.mul_sum]
  have hs := mul_le_mul_of_nonneg_left (schur_sum D hD hn h w) (show 0 ≤ 2*t^4 by positivity)
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [hs]

end Pulse

end Kondo
