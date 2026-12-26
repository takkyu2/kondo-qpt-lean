module

public import Kondo.DimLower
public import Kondo.EndBudget

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Dimer

open Mirror

variable {V : Type} [Fintype V] {K : V → V → ℝ} {η : V → ℝ} {σ : V → V}
  {a b s w : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

def cubeMate {m : ℕ} (x : Cube m) := step x (0,decide (cubeColor x = 1))

theorem mate_color {m : ℕ} (x : Cube m) : cubeColor (cubeMate x) = -cubeColor x :=
  cube_bipartite _ _

theorem mate_twice (m : ℕ) : Function.Involutive (@cubeMate m) := by
  intro x
  have hs : cubeColor x = 1 ∨ cubeColor x = -1 :=
    sq_eq_one_iff.mp (by rw [pow_two,(cube_bip m).1])
  have he : decide (cubeColor (cubeMate x) = 1) = !(decide (cubeColor x = 1)) := by
    rw [mate_color]
    rcases hs with h|h <;> norm_num [h]
  change step (cubeMate x) (0,decide (cubeColor (cubeMate x) = 1)) = x
  rw [he]
  exact back x (0,decide (cubeColor x = 1))

theorem without_self {A B : ℝ} (J : V → V → ℝ)
    (hs : ∀ x, B ≤ freeK J a x x) (hk : ∀ x, kernelNorm J a x ≤ A) :
    offMass (freeK J a) ≤ (Fintype.card V:ℝ) * (A-B) := by
  have he (i : V) :
      (∑ j, if i = j then 0 else freeK J a j i) + freeK J a i i = kernelNorm J a i := by
    conv_lhs => rhs; rw [show freeK J a i i =
      ∑ j, if i = j then freeK J a j i else 0 by simp]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h]
  have hh (i : V) : (∑ j, if i = j then 0 else freeK J a j i) ≤ A-B := by
    linarith only [he i,hs i,hk i]
  exact (sum_le_sum (s := univ) (fun i _ => hh i)).trans_eq (by simp [mul_sub])

theorem match_sum (h : ∀ x, b ≤ K (σ x) x) :
    (Fintype.card V:ℝ)*b ≤ ∑ x, K (σ x) x := by
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

end Dimer

end Kondo
