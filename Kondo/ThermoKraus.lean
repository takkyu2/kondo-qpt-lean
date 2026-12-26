module

public import Kondo.KronHeat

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

def across (K : W → W → ℝ) (A B : W → Matrix I I ℝ) :=
  ∑ i, ∑ j, K i j • (A i ⊗ₖ B j)

omit [Fintype D] [Fintype I] [DecidableEq I] in
theorem paired {K : W → W → ℝ} (hk : (Matrix.of K).PosSemidef)
    (A : D → W → Matrix I I ℝ) : Good (fun a b => across K (A a) (A b)) := by
  obtain ⟨R,hr,he⟩ := Mirror.sqrt_pos hk
  have hi (i j : W) : K i j = ∑ k, R k i * R k j := by
    change Matrix.of K i j = _
    rw [← he,Matrix.mul_apply]
    exact sum_congr rfl fun k _ => by rw [show R k i = R i k from congrArg (fun M : Matrix W W ℝ => M i k) (Fold.real_pos_trans hr)]
  refine ⟨W,inferInstance,fun a k => ∑ i, R k i • A a i,fun a b => ?_⟩
  ext ⟨i,j⟩ ⟨p,q⟩
  simp only [across,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,kronecker_apply,
    hi,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Thermo

end Kondo
