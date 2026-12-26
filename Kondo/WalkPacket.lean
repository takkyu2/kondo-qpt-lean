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

def packet (T : Matrix V V ℝ) (n : ℕ) (i : V) : V → ℝ := (T^n).col i

def pair (T : Matrix V V ℝ) (n : ℕ) (i : V) := packet T n i + packet T (n+1) i

theorem step (T : Matrix V V ℝ) (n : ℕ) (i : V) :
    T *ᵥ packet T n i = packet T (n+1) i := by
  rw [packet,packet,pow_succ']
  rfl

theorem Graph.ones (h : Graph J η T) (n : ℕ) (i : V) : ∑ j, packet T n i j = 1 :=
  sum_col_of_mem_doublyStochastic (pow_mem h.prob n) i

theorem Graph.positive (h : Graph J η T) (n : ℕ) (i j : V) : 0 ≤ packet T n i j :=
  nonneg_of_mem_doublyStochastic (pow_mem h.prob n)

theorem Graph.bip (h : Graph J η T) {i j : V} (ht : T i j ≠ 0) : η i = -η j := by
  refine h.alt i j fun he => ht ?_
  have := h.link i j
  rw [he] at this
  linarith

theorem Graph.parity (h : Graph J η T) (n : ℕ) {i j : V} (ht : packet T n i j ≠ 0) :
    η j = (-1:ℝ)^n * η i := by
  induction n generalizing j with
  | zero =>
    by_cases he : j = i
    · simp [he]
    simp [packet,Matrix.col,he] at ht
  | succ n ih =>
    rw [← step,Matrix.mulVec,dotProduct] at ht
    obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero ht
    rw [h.bip (left_ne_zero_of_mul hx),ih (right_ne_zero_of_mul hx),pow_succ]
    ring

theorem Graph.odd (h : Graph J η T) (n : ℕ) (i : V) : (T^(2*n+1)) i i = 0 := by
  by_contra hn
  have he := h.parity (2*n+1) (i := i) (j := i) hn
  rw [pow_succ,pow_mul,neg_one_sq,one_pow] at he
  have hh := h.sign i
  have hz : η i = 0 := by linarith
  rw [hz] at hh
  norm_num at hh

end Diffusion

end Kondo
