module

public import Kondo.WalkSignal
public import Kondo.WalkSample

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

theorem root_bound (ha : 0 < a) (hg : 0 < g) (hc : 0 ≤ C)
    (he : 0 ≤ e) (hs : 0 ≤ s) (ht : t ≤ C*g^2*s)
    (hh : r^2 ≤ Probe.rate a * (2/3 * e) * (a*t) + (g*ε)^2) (hε : 0 < ε) :
    |r| ≤ g*(price a C * √(e*s) + ε) := by
  have hp : 0 ≤ price a C := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht ha.le)
    (show 0 ≤ Probe.rate a*(2/3*e) by unfold Probe.rate; positivity)
  refine hh.trans ((add_le_add_left hu _).trans ?_)
  have hv : Probe.rate a*(2/3*e)*(a*(C*g^2*s)) = g^2*(price a C * √(e*s))^2 := by
    rw [price,mul_pow (√_),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    unfold Probe.rate
    field_simp
    ring
  rw [hv,mul_pow g,mul_pow g]
  nlinarith only [show 0 ≤ g^2*(price a C*√(e*s))*ε by positivity]

variable {A : Op V}

def Tested (J : V → V → ℝ) (T X : Matrix V V ℝ) (n : ℕ) (p ε : ℝ) :=
  ∀ i v, Test J n i v → ∀ P ∈ doublyStochastic ℝ V,
    |mixed X ((1-T) *ᵥ v) (P *ᵥ v)| ≤ p * √(energy T v * (v ⬝ᵥ v)) + ε

end Diffusion

end Kondo
