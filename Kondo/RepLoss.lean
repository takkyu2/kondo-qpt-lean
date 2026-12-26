module

public import Kondo.RepRange

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Rep

open Kondo.Flow

open DOS Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J K R : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {ω : Op V →ₗ[ℝ] ℝ}
  {g u a b c d r s t T ℓ : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

theorem Region.loss (h : Region J g u ℓ) (i : V) :
    lossR J (g/20) (2*g) (2*g) i ≤ g^2*ℓ^2 := by
  have hg := h.pos
  have hl : 18*ℓ ≤ ℓ^2 := by nlinarith only [h.low,h.nonneg]
  have hq := mul_le_mul_of_nonneg_left (h.col i)
    (show 0 ≤ (g/20+2*g)*(g/20/2+2*g)/2 by positivity)
  have ht := mul_le_mul_of_nonneg_left (h.tail i) (show 0 ≤ 2*g*(2*g) by positivity)
  simp only [lossR,lowLoss,Nat.cast_ofNat]
  linarith only [hq,ht,mul_le_mul_of_nonneg_left hl (sq_nonneg g),sq_nonneg (g*ℓ)]

theorem Region.budget (h : Region J g u ℓ) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hs : s ∈ Set.Icc 0 g) (i : V) :
    lossR J (g/20) (2*g) (2*g) i +
        (s*Real.sqrt 2*(g*ℓ)+2*u*(g*ℓ))*kernelNorm J (g/20) i ≤ 4/10^18*g := by
  have hg := h.pos
  have hu := h.u0
  have hl := h.nonneg
  have hk : 0 ≤ kernelNorm J (g/20) i :=
    sum_nonneg fun y _ => (cutoff_kernel hj hp h.mid.1).2.1 y i
  have h1 : s*Real.sqrt 2*(g*ℓ) + 2*u*(g*ℓ) ≤ 3*g^2*ℓ := by
    have hh : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul hs.2 hh (by positivity) hg.le)
        (show 0 ≤ g*ℓ by positivity),
      mul_le_mul_of_nonneg_right h.u8 (show 0 ≤ g*ℓ by positivity),
      show 0 ≤ g^2*ℓ by positivity]
  have h2 : ℓ ≤ ℓ^2 := by nlinarith only [h.low,sq_nonneg (ℓ-18)]
  have h3 : g*ℓ^2 ≤ 7/10^19 := h.scale.symm ▸ tiny hg h.small_g
  linarith only [h.loss i,mul_le_mul h1 (h.ker i) hk (by positivity),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg g),mul_le_mul_of_nonneg_left h3 hg.le,hg]

end Rep

end Kondo
