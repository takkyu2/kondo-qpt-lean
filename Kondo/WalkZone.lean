module

public import Kondo.WalkEnergy
public import Kondo.WalkPacket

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

open Growth Pulse

omit [DecidableEq V] in
theorem expand {k' : V} (hi : i ∈ ball J j n) (hk : i = k' ∨ J i k' ≠ 0) :
    k' ∈ ball J j (n+1) := by
  simp only [ball,mem_filter,mem_univ,true_and] at hi ⊢
  exact fun h => hi (reach_prev h hk)

omit [DecidableEq V] in
theorem center (i : V) (J : V → V → ℝ) : i ∈ ball J i 0 := by simp [ball]

theorem Graph.live (h : Graph J η T) (ht : packet T n i j ≠ 0) : j ∈ ball J i n := by
  induction n generalizing j with
  | zero =>
    by_cases he : j = i
    · rw [he]; exact center i J
    simp [packet,Matrix.col,he] at ht
  | succ n ih =>
    rw [← step,Matrix.mulVec,dotProduct] at ht
    obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero ht
    apply expand (ih (right_ne_zero_of_mul hx))
    refine .inr fun he => left_ne_zero_of_mul hx ?_
    have hh := h.link x j
    rw [he,h.rev] at hh
    linarith

def Test (J : V → V → ℝ) (n : ℕ) (i : V) (v : V → ℝ) : Prop :=
  (∀ j, 0 ≤ v j) ∧ (∑ j, v j) ≤ 2 ∧ ∀ j, v j ≠ 0 → j ∈ ball J i n

theorem Graph.test (h : Graph J η T) (n : ℕ) (i : V) : Test J n i (packet T n i) :=
  ⟨h.positive n i,by rw [h.ones]; norm_num,fun _ ht => h.live ht⟩

theorem Graph.double (h : Graph J η T) (n : ℕ) (i : V) : Test J (n+1) i (pair T n i) := by
  refine ⟨fun j => add_nonneg (h.positive n i j) (h.positive (n+1) i j),?_,fun j ht => ?_⟩
  · simp only [pair,Pi.add_apply,sum_add_distrib,h.ones]
    norm_num
  by_cases he : packet T n i j = 0
  · simp only [pair,Pi.add_apply,he,zero_add] at ht
    exact h.live ht
  exact expand (h.live he) (.inl rfl)

theorem Graph.start (h : Graph J η T) (ht : Test J n i v)
    (y : V × V) (hy : field J v y ≠ 0) : y.1 ∈ ball J i (n+1) := by
  by_cases he : v y.1 = 0
  · apply expand (ht.2.2 y.2 (by intro hv; simp [field,hv,he] at hy))
    exact .inr (fun hz => by simp [field,(h.reversible _ _).mp hz] at hy)
  exact expand (ht.2.2 _ he) (.inl rfl)

end Diffusion

end Kondo
