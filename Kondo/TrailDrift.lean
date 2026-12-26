module

public import Kondo.TrailProp

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

def relativeHeat (A B : Op V) (s : ℝ) := exp (s • A) * exp ((-s) • B)

theorem relative_deriv (A B : Op V) (s : ℝ) :
    HasDerivAt (relativeHeat A B)
      (Slab.motion A (A-B) s * relativeHeat A B s) s := by
  have hx := (hasDerivAt_exp_smul_const' B (-s)).scomp s (hasDerivAt_id' s).neg
  have hh := (hasDerivAt_exp_smul_const A s).mul hx
  convert! hh using 1
  simp only [relativeHeat,Function.comp_def,Slab.motion,neg_smul,
    one_smul,mul_neg,mul_assoc]
  rw [← mul_assoc (exp (-(s • A))) (exp (s • A)),exp_cancel,one_mul,
    sub_mul,mul_sub,sub_eq_add_neg]
  rfl

theorem heat_flow (A B : Op V) {t k : ℝ} (ht : 0 ≤ t)
    (hc : ∀ s ∈ Set.Icc (0:ℝ) t, Cap (Slab.motion A (A-B) s) k) :
    Cap (slabHeat A (-t) * slabHeat B t) (Real.exp (k*t)) := by
  rw [slabHeat,slabHeat,neg_neg]
  exact gram_flow (B := relativeHeat A B) (Q := Slab.motion A (A-B)) ht
    (by simp [relativeHeat]) (relative_deriv _ _) hc

end Growth

end Kondo
