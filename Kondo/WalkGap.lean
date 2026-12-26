module

public import Kondo.WalkTests
public import Kondo.WalkSmooth
public import Kondo.WalkTel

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

variable [Nonempty V] {p : ℝ}

def Return (T : Matrix V V ℝ) (n : ℕ) := ∀ i, (T^(2*n)) i i = Trinomial.back n

theorem side (h : Graph J η T) (hr : Return T n) (hp : P ∈ doublyStochastic ℝ V)
    (ht : Tested J T X n p ε) :
    |monitor T (X*P) (2*n) - smooth T (X*P) n| ≤ (p*Trinomial.back n+ε)/2 := by
  have hd (i : V) := ht i _ (h.test n i) P hp
  simp only [h.energy_single,h.norm,show ∀ j, (T^(2*n)) j j = Trinomial.back n from hr,← sq,Real.sqrt_sq (back_nn _)] at hd
  have hh := average hd
  rw [pure h] at hh
  rw [smooth,show ∀ x y : ℝ, x-(x+y)/2=(x-y)/2 by intros; ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  gcongr

theorem split_step (h : Graph J η T) (hr : Return T n) (hr' : Return T (n+1))
    (hp : P ∈ doublyStochastic ℝ V) (ht : Tested J T X (n+1) p ε) :
    2*(smooth T (X*P) n - smooth T (X*P) (n+1)) ≤
      p * √((Trinomial.back n-Trinomial.back (n+1))*(Trinomial.back n+Trinomial.back (n+1))) + ε := by
  have hd (i : V) := ht i _ (h.double n i) P hp
  simp only [h.energy_pair,h.pair_norm,show ∀ j, (T^(2*n)) j j = Trinomial.back n from hr,
    show ∀ j, (T^(2*(n+1))) j j = Trinomial.back (n+1) from hr'] at hd
  have hh := average hd
  rw [smooth_step h] at hh
  exact (le_abs_self _).trans hh

end Diffusion

end Kondo
