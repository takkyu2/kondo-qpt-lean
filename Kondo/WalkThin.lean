module

public import Kondo.WalkStop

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

theorem rare (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, k*(Trinomial.back (2*n)/4) ≤ ε := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((k:ℝ)/ε)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 1] with n hn hn'
  have hm : (k:ℝ)/ε ≤ n := hM.le.trans (Nat.cast_le.mpr hn)
  have hx := back_upper (by omega : 1 ≤ 2*n)
  push_cast at hx
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx (by norm_num : (0:ℝ) ≤ 4))
    (Nat.cast_nonneg k)).trans ?_
  rw [div_le_iff₀ hε] at hm
  have : 0 < (n:ℝ) := by positivity
  field_simp
  nlinarith

theorem thin {ω : Op (Honey L) →ₗ[ℝ] ℝ} (hw : State ω) (i j : Honey L) :
    spin honeyColor ω i j ≤ 1/4 := by
  have h := hw.zz_abs i j
  refine (le_abs_self _).trans ?_
  simp only [spin,Matrix.of_apply,abs_mul,(honey_graph L).sign_abs,one_mul]
  exact h

end Diffusion

end Kondo
