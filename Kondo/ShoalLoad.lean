module

public import Kondo.JointSum
public import Kondo.JointBands

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Shoal

open Real DOS Readout Diffusion Trinomial

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {T B : Matrix V V ℝ}
  {e τ f η : V → ℝ} {ω : Op V →ₗ[ℝ] ℝ} {b c a h d D C L' : ℝ}
  {L n m : ℕ}

theorem pair_weight (he : Eigen K U e) (hf : ∀ k, B *ᵥ U k = f k • U k)
    (hp : ∀ i, η i*η i = 1) (i j : V) :
    ∑ k, f k * (U k i*η i-U k j*η j)^2 =
      B i i + B j j - 2*(η i*η j)*B i j := by
  have ha (k : V) : (U k i*η i-U k j*η j)^2 =
      U k i*U k i+U k j*U k j-2*(η i*η j)*(U k i*U k j) := by
    rw [sub_sq,mul_pow,mul_pow,sq (η i),sq (η j),hp,hp]
    ring
  simp only [ha,mul_sub,mul_add,mul_left_comm (f _) (2*(_*_)),sum_sub_distrib,
    sum_add_distrib,← Finset.mul_sum,Joint.reconstruct he hf]

theorem weighted (he : Eigen K U e) (hf : ∀ k, B *ᵥ U k = f k • U k)
    (hp : ∀ i, η i*η i = 1) (hs : ∀ i j, K i j = K j i)
    (hz : ∀ i j, 0 ≤ K i j*(η i*η j*zz ω i j))
    (hb : ∀ i, B i i ≤ b) (hc : ∀ i j, -(η i*η j)*B i j ≤ c) :
    (∑ k, f k * Readout.load K η ω (U k)) ≤ 2*(b+c)*offMoment K η ω := by
  simp only [Readout.load,offMoment,Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  simp only [hij,↓reduceIte,hs j i,mul_left_comm (f _) (K i j * _),← Finset.mul_sum,
    pair_weight he hf hp]
  rw [mul_comm (2*(b+c))]
  apply mul_le_mul_of_nonneg_left _ (hz i j)
  linarith only [hb i,hb j,hc i j]

end Shoal

end Kondo
