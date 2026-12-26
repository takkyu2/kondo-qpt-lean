module

public import Kondo.ModeTrace

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Readout

variable {V : Type} [Fintype V] {J K U : V → V → ℝ} {η f g v w e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ}

def links (K : V → V → ℝ) (i j : V) := if i = j then 0 else K i j
def degree (K : V → V → ℝ) (i : V) := ∑ j, links K i j

theorem Eigen.links (h : Eigen K U e) (k i : V) :
    (degree K i-e k)*U k i = ∑ j, Readout.links K i j * U k j := by
  rw [sub_mul,← h.2.2,degree,Finset.sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hi : i = j
  · simp [hi,Readout.links]
  · simp only [Readout.links,hi,↓reduceIte]
    ring

theorem Eigen.inverse (h : Eigen K U e) (i j : V) :
    ∑ k, (degree K i-e k)*(U k i * U k j) = Readout.links K i j := by
  simp only [← mul_assoc,h.links,Finset.sum_mul]
  rw [sum_comm]
  simp only [mul_assoc,← Finset.mul_sum,h.2.1,mul_ite,mul_zero,mul_one,
    sum_ite_eq',mem_univ,↓reduceIte]

theorem Eigen.moment (h : Eigen K U e) (hk : ∀ i j, K i j = K j i)
    {D : ℝ} (hd : ∀ i, degree K i = D) (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) :
    ∑ k, (D-e k)*mass η ω (U k) = offMoment K η ω := by
  rw [wsum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← hd i,h.inverse,Readout.links,hk i j,ite_mul,zero_mul]

end Readout

end Kondo
