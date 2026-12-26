module

public import Kondo.LogKernel

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

open Levels

theorem honey_frequencies (L : ℕ) (s : ℝ)
    (hs : 0 < s) (hs' : s ≤ 1) (hv : 4000 ≤ ((L:ℝ)+3)*s) (x : Honey L) :
    let ℓ := Real.log s⁻¹
    qSq (honeyJ L) x s ≤ 0.742 + 0.381*ℓ ∧ kernelNorm (honeyJ L) s x ≤ 0.338 ∧
    tails s (fun v => qSq (honeyJ L) x v / v) ≤
      (0.742*ℓ + 0.381/2*ℓ^2 + 0.7*(0.742+0.381*ℓ) + 1/2)/Real.pi := by
  have h := DOS.honey_log L hs hv
  refine ⟨h x s ⟨le_rfl,hs'⟩,?_,DOS.logR_le honey_symm hs hs' h x⟩
  apply (DOS.kernel_le honey_symm hs hs' (by norm_num) h x).trans
  rw [div_le_iff₀ (by positivity)]
  linarith [Real.pi_gt_d4]

theorem cube_integrals (M : ℕ) (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) (x : Cube M) :
    kernelNorm (cubeJ M) s x ≤ 0.372 ∧
    tails s (fun v => qSq (cubeJ M) x v / v) ≤
      (4/3*(Real.log s⁻¹+7/10)+1/2)/Real.pi := by
  have h := DOS.cube_log M hs
  refine ⟨?_,DOS.log_tail cube_symm hs hs' x (DOS.cube_q x hs)⟩
  apply (DOS.kernel_le cube_symm hs hs' le_rfl h x).trans
  rw [div_le_iff₀ (by positivity)]
  linarith [Real.pi_gt_d4]

theorem band_integral (J : V → V → ℝ) (U : Matrix V V ℝ) (e : V → ℝ)
    (h : FreeModes J U e) (hj : ∀ i j, J i j = J j i)
    (s P m : ℝ) (hs : 0 < s) (hs' : s ≤ 1) (hp : 0 ≤ P) (hm : 0 ≤ m) (x : V)
    (hq : qSq J x s ≤ P^2) :
    bandLoss U e s⁻¹ 0 m x ≤ 2*s*P + m*(1+P*Real.log s⁻¹) := by
  exact DOS.band_log h hj hs hs' hp hm x hq

end Kondo
