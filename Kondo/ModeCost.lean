module

public import Kondo.DrawGain

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Readout

variable {V : Type} [Fintype V] {J K U : V → V → ℝ} {η f g v w e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ}

def mass (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) (v : V → ℝ) :=
  ω (dir η v * dir η v)

def load (K : V → V → ℝ) (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) (v : V → ℝ) :=
  ∑ i, ∑ j, K i j * (η i*η j*zz ω i j) * (v i*η i-v j*η j)^2

theorem spread_scale (U : V → V → ℝ) (η f : V → ℝ) (i j : V) :
    spread (scale U f) η i j = ∑ k, f k^2*(U k i*η i-U k j*η j)^2 := by
  refine sum_congr rfl fun k _ => ?_
  simp only [scale]
  ring

theorem damage_scale (hs : ∀ i j, 0 ≤ K i j * (η i*η j*zz ω i j))
    (U : V → V → ℝ) (f : V → ℝ) :
    damage (scale U f) K η ω ≤ ∑ k, f k^2/8 * load K η ω (U k) := by
  simp only [damage,load,Nat.cast_ofNat,Finset.mul_sum]
  rw [sum_comm (f := fun k i => ∑ j, f k ^ 2 / 8 *
    (K i j * (η i * η j * zz ω i j) * (U k i * η i - U k j * η j)^2))]
  refine sum_le_sum fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  have h : 1-Real.exp (-spread (scale U f) η i j/8) ≤ spread (scale U f) η i j/8 := by
    linarith only [Real.add_one_le_exp (-spread (scale U f) η i j/8)]
  apply (mul_le_mul_of_nonneg_left h (hs i j)).trans
  rw [spread_scale,Finset.sum_div,Finset.mul_sum]
  exact le_of_eq (sum_congr rfl fun k _ => by ring)

theorem Eigen.read (h : Eigen K U e) (hs : ∀ i j, 0 ≤ K i j * (η i*η j*zz ω i j))
    {δ : ℝ} (ht : ∀ F G : V → V → ℝ,
      ω (gain K η F G) - damage F K η ω - ∑ k, fee K (G k) ≤ δ)
    (f g : V → ℝ) :
    ∑ k, (e k * (f k*g k - (f k*g k)^2/2) * mass η ω (U k) -
      (f k^2/8 * load K η ω (U k) + e k * g k^2/2)) ≤ δ := by
  have a := ht (scale U f) (scale U g)
  rw [h.operator,map_sum] at a
  simp only [map_smul,smul_eq_mul,h.quadratic] at a
  rw [sum_sub_distrib,sum_add_distrib]
  unfold mass
  linarith only [a,damage_scale hs U f]

end Readout

end Kondo
