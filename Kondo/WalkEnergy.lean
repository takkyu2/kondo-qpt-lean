module

public import Kondo.WalkLaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Diffusion

open Real Trinomial

variable {V : Type} [Fintype V] [DecidableEq V] {J K : V → V → ℝ} {η f v w : V → ℝ}
  {T B P X Y : Matrix V V ℝ} {o : V → ℕ} {ω : Op V →ₗ[ℝ] ℝ}
  {a g C D ε k e r s t c : ℝ} {n m L : ℕ} {i j : V}

def energy (T : Matrix V V ℝ) (v : V → ℝ) := v ⬝ᵥ ((1-T) *ᵥ v)

def field (J : V → V → ℝ) (v : V → ℝ) (ij : V × V) :=
  if J ij.1 ij.2 = 0 then 0 else (v ij.1-v ij.2)/3

theorem Graph.reversible (h : Graph J η T) (i j : V) : J i j = 0 ↔ J j i = 0 := by
  have he : J i j ^ 2 = J j i ^ 2 := by rw [h.link,h.link,h.rev]
  simpa only [sq_eq_zero_iff] using (show J i j ^ 2 = 0 ↔ J j i ^ 2 = 0 by rw [he])

theorem Graph.skew (h : Graph J η T) (v : V → ℝ) : Arrows.Skew (field J v) := by
  intro i j
  simp only [field,h.reversible j i]
  split <;> ring

theorem Graph.source (h : Graph J η T) (v : V → ℝ) :
    Arrows.source J η (field J v) = (fun i => η i * ((1-T) *ᵥ v) i) := by
  funext i
  have he (j : V) :
      J i j ^ 2 * field J v (i,j) = v i*T i j - T i j*v j := by
    by_cases hz : J i j = 0
    · have ht : T i j = 0 := by have := h.link i j; rw [hz] at this; linarith
      simp [hz,ht]
    rw [h.link]
    simp only [field,ite_eq_right hz]
    ring
  rw [Arrows.source,sub_mulVec,one_mulVec,Pi.sub_apply]
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,h.rows,mul_one,Matrix.mulVec,dotProduct]

theorem Graph.amount (h : Graph J η T) (v : V → ℝ) :
    Arrows.cost J (field J v) = 2/3 * energy T v := by
  have he (i j : V) : (J i j*field J v (i,j))^2 =
      (T i j*(v i)^2 + T i j*(v j)^2 - 2*(v i*(T i j*v j)))/3 := by
    by_cases hz : J i j = 0
    · have ht : T i j = 0 := by have := h.link i j; rw [hz] at this; linarith
      simp [hz,ht]
    rw [mul_pow,h.link]
    simp only [field,ite_eq_right hz]
    ring
  have ha : (∑ i, ∑ j, T i j*(v j)^2) = ∑ i, (v i)^2 := by
    rw [sum_comm]
    simp only [← Finset.sum_mul,h.cols,one_mul]
  simp only [Arrows.cost,Arrows.row,he,← Finset.sum_div,sum_sub_distrib,sum_add_distrib]
  rw [ha,energy,sub_mulVec,one_mulVec,dotProduct_sub]
  simp only [← Finset.sum_mul,h.rows,one_mul,← Finset.mul_sum,
    Matrix.mulVec,dotProduct,← sq]
  ring

end Diffusion

end Kondo
