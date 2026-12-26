module

public import Kondo.Admissible
public import Kondo.RatePoly

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Interpolate

open Kondo.Path Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K R : V → V → ℝ} {η : V → ℝ}
  {A B D X Y : Op V} {ω : Op V →ₗ[ℝ] ℝ}
  {g u a b c d r s t T ℓ : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

theorem combine (hx : Extra o η X a) (hy : Extra o η Y b) (hc : a+b ≤ c) :
    Extra o η (X+Y) c := by
  refine ⟨by rw [transpose_add,hx.sym,hy.sym],?_,?_,?_,?_⟩
  · intro i t
    rw [comm_addR,hx.idle,hy.idle,add_zero]
  · rw [comm_addR,hx.spin,hy.spin,add_zero]
  · rw [comm_addR,hx.pair,hy.pair,add_zero]
  intro i
  rw [comm_addR]
  exact ((hx.bound i).add (hy.bound i)).mono hc

theorem auxiliary (h : DOS.WeakBox J g ℓ) (o : V → ℕ)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hs : s ∈ Set.Icc 0 g) (hr : ∀ i, incidence R η i ≤ 100) :
    Extra o η (g^2 • rkky R η + (0-s^2) • rkky (freeK J (g/20)) η) (0.001*g) := by
  apply combine (a := 125*g^2) (b := 5/4*g^2)
  · apply extra_rkky
    intro i
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_left (hr i) (sq_nonneg g)]
  · apply extra_rkky
    intro i
    rw [zero_sub,abs_neg,abs_of_nonneg (sq_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_left ((h.matching hj hp).1 i) (sq_nonneg s),
      pow_le_pow_left₀ hs.1 hs.2 2]
  linarith only [mul_le_mul_of_nonneg_left h.tiny h.pos.le,h.pos]

end Interpolate

end Kondo
