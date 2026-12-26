module

public import Kondo.ThermoMap
public import Kondo.ThermoKraus

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Thermo

open Choi Mirror

variable {V W D I : Type} [Fintype V] [Fintype W] [Fintype D] [Fintype I] [DecidableEq I]
  {l r : W → V} (h : Function.Bijective (Sum.elim l r))
  {J K : V → V → ℝ} {η f a b : V → ℝ} {σ : W → ℝ} {Z : Atom}
  {A B X Y : Op V} {c d t T : ℝ}

theorem within_l (K : W → W → ℝ) (A : W → Op W) :
    (∑ i, ∑ j, K i j • (((A i)ᵀ * A j) ⊗ₖ (1 : Op W))) = score K A ⊗ₖ (1 : Op W) := by
  ext ⟨i,j⟩ ⟨p,q⟩
  simp only [score,Matrix.sum_apply,kronecker_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.sum_mul,mul_assoc]

theorem within_r (K : W → W → ℝ) (A : W → Op W) (ha : Mirror.usual A) :
    (∑ i, ∑ j, K i j • ((1 : Op W) ⊗ₖ (A i * (A j)ᵀ))) = (1 : Op W) ⊗ₖ score K A := by
  ext ⟨i,j⟩ ⟨p,q⟩
  simp only [score,Matrix.sum_apply,kronecker_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.mul_sum,ha _ _]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

include h in
theorem divide {M : Type} [AddCommMonoid M] (F : V → M) :
    ∑ i, F i = (∑ i, F (l i)) + ∑ i, F (r i) := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ h) F,Fintype.sum_sum_type]
  rfl

end Thermo

end Kondo
