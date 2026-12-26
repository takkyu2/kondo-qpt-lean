module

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

variable {s : V → Bool}

def like (B : Matrix V V ℝ) (s : V → Bool) (i j : V) :=
  if s i = s j then B i j else 0

def unlike (B : Matrix V V ℝ) (s : V → Bool) (i j : V) :=
  if s i = s j then 0 else B i j

def distinctPair (B : Matrix V V ℝ) (s : V → Bool) (i j k : V) :=
  if j = k then 0 else unlike B s i j * unlike B s i k

omit [Fintype V] in
theorem triangle (ha : 0 ≤ a) (hd : ∀ i, B i i = 0) (hn : ∀ i j, 0 ≤ B i j)
    (hs : ∀ i j, B i j = B j i) (hu : ∀ i j, s i = s j → B i j ≤ a) (i j k : V) :
    B i j*B i k*B j k ≤ a*(like B s i j*like B s i k +
      distinctPair B s i j k+distinctPair B s j i k+distinctPair B s k i j) := by
  have hh (i j k : V) : 0 ≤ distinctPair B s i j k := by
    simp only [distinctPair,unlike]
    split_ifs <;> first | simp | exact mul_nonneg (hn _ _) (hn _ _)
  have hl (i j : V) : 0 ≤ like B s i j := by unfold like; split; exact hn i j; exact le_rfl
  have h0 := mul_nonneg ha (add_nonneg (add_nonneg
    (add_nonneg (mul_nonneg (hl i j) (hl i k)) (hh i j k)) (hh j i k)) (hh k i j))
  by_cases hij : i=j
  · have : B i j = 0 := by rw [hij,hd]
    simpa only [this,zero_mul] using h0
  by_cases hik : i=k
  · have : B i k = 0 := by rw [hik,hd]
    simpa only [this,mul_zero,zero_mul] using h0
  by_cases hjk : j=k
  · have : B j k = 0 := by rw [hjk,hd]
    simpa only [this,mul_zero] using h0
  simp only [like,distinctPair,hij,hik,hjk,↓reduceIte,unlike,hs j i,hs k i,hs k j]
  have h1 (h : s j = s k) := mul_le_mul_of_nonneg_left (hu j k h) (mul_nonneg (hn i j) (hn i k))
  have h2 (h : s i = s k) := mul_le_mul_of_nonneg_left (hu i k h) (mul_nonneg (hn i j) (hn j k))
  have h3 (h : s i = s j) := mul_le_mul_of_nonneg_left (hu i j h) (mul_nonneg (hn i k) (hn j k))
  cases hi : s i <;> cases hj : s j <;> cases hk : s k <;> simp [hi,hj,hk] at * <;>
    linarith only [h1,h2,h3]

end Shoal

end Kondo
