module

public import Kondo.ShieldRim

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Arrows

open Pulse Mirror Growth

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  {g u a t ε : ℝ} {f b c : V × V → ℝ}

def row (J : V → V → ℝ) (f : V × V → ℝ) (i : V) := ∑ j, (J i j * f (i,j))^2

def cost (J : V → V → ℝ) (f : V × V → ℝ) := ∑ i, row J f i

def source (J : V → V → ℝ) (η : V → ℝ) (f : V × V → ℝ) (i : V) :=
  η i * ∑ j, J i j ^ 2 * f (i,j)

theorem row_nn (J : V → V → ℝ) (f : V × V → ℝ) (i : V) : 0 ≤ row J f i :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem bond_row {D : Type} [Fintype D] (v : V → D → V) (w : V → D → ℝ) (i : V)
    (hi : Function.Injective (v i)) (f : V × V → ℝ) :
    row (bonds v w) f i = ∑ d, (w i d * f (i,v i d))^2 := by
  have he (j : V) : (bonds v w i j * f (i,j))^2 =
      ∑ d, if v i d = j then (w i d * f (i,v i d))^2 else 0 := by
    by_cases h : ∃ d, v i d = j
    · obtain ⟨d,rfl⟩ := h
      simp [bonds_at v w i hi,hi.eq_iff]
    push Not at h
    simp [bonds,h]
  simp only [row,he]
  rw [sum_comm]
  simp

theorem source_sq (hp : bipartite J η) (hs : sparse J) (f : V × V → ℝ) :
    ∑ i, (source J η f i)^2 ≤ 3 * cost J f := by
  rw [cost,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [source,mul_pow,pow_two (η i),hp.1,one_mul]
  have he := sum_mul_sq_le_sq_mul_sq univ (J i) (fun j => J i j * f (i,j))
  simp only [← mul_assoc,← sq] at he
  exact he.trans (mul_le_mul_of_nonneg_right (hs i) (row_nn _ _ _))

end Arrows

end Kondo
