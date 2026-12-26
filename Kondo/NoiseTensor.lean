module

public import Kondo.NoiseVacuum

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick

variable {I J D V : Type} {C : I → I → ℝ} {G H : List I → ℝ}
  {p : J → I} {a : J → ℝ} {K : J → J → ℝ} {W : List J}
  {r s b m t : ℝ}

def tensor (u : V → ℝ) (v : D → ℝ) (x : V × D) := u x.1*v x.2

variable [Fintype V] [Fintype D] {q : I → ℕ}

theorem tensor_dot (u u' : V → ℝ) (v v' : D → ℝ) :
    tensor u v ⬝ᵥ tensor u' v' = (u ⬝ᵥ u')*(v ⬝ᵥ v') := by
  simp only [tensor,dotProduct,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem tensor_le {u : V → ℝ} {v : D → ℝ} (hu : u ⬝ᵥ u ≤ 1) (hv : size v ≤ b) :
    size (tensor u v) ≤ b := by
  apply le_of_sq_le_sq _ ((nonneg v).trans hv)
  rw [← dot_sq,tensor_dot,dot_sq v]
  exact (mul_le_of_le_one_left (sq_nonneg _) hu).trans (pow_le_pow_left₀ (nonneg v) hv 2)

theorem Tri.gaussian (h : Tri V C q b) (hc : ∀ x y, C y x = -C x y) :
    Gaussian C (b+b) := by
  rintro J p K ⟨_,D,hD,u,hu,hk⟩ W
  have hr (i : J) : u i ⬝ᵥ u i ≤ 1 := by simpa using hu i
  have hs (i j : J) : K j i = -K i j := by rw [hk,hk,hc (p i),dotProduct_comm,mul_neg]
  let k : Tri (D × V) K (q ∘ p) b :=
    ⟨fun i => tensor (u i) (h.left (p i)),fun j => tensor (u j) (h.right (p j)),
      h.pos,fun i j hij => by rw [tensor_dot,h.eq _ _ hij,hk],
      fun i => tensor_le (hr i) (h.rows _),fun i => tensor_le (hr i) (h.cols _)⟩
  exact k.bound hs W

end Noise

end Kondo
