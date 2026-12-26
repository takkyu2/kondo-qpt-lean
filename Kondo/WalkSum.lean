module

public import Kondo.WalkGap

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

theorem full_sum (h : Graph J η T) (hm : 1 < m) (hn : m ≤ n) (hp : P ∈ doublyStochastic ℝ V)
    (hc : 0 ≤ p) (hr : ∀ i ≤ n, Return T i) (ht : ∀ i ≤ n, Tested J T X i p ε) :
    2*(smooth T (X*P) m - smooth T (X*P) n) ≤
      p*(√2*(drop m-drop n)) + ((n-m:ℕ):ℝ)*ε := by
  have hu (k : ℕ) (hk : k ∈ Ico m n) :=
    split_step h (hr k (mem_Ico.mp hk).2.le) (hr (k+1) (mem_Ico.mp hk).2)
      hp (ht (k+1) (mem_Ico.mp hk).2)
  have ha := sum_le_sum hu
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,sum_const,Nat.card_Ico,nsmul_eq_mul] at ha
  have hs := Finset.sum_Ico_sub (smooth T (X*P)) hn
  simp only [Finset.sum_sub_distrib] at hs ha
  refine le_trans (le_of_eq ?_) (ha.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (sum_decay hm hn) hc) _))
  linarith only [hs]

def remainder (m : ℕ) := (√2*drop m+Trinomial.back m)/2

theorem tail (h : Graph J η T) (hm : 1 < m) (hn : m ≤ n) (hp : P ∈ doublyStochastic ℝ V)
    (hc : 0 ≤ p) (hr : ∀ i ≤ n, Return T i) (ht : ∀ i ≤ n, Tested J T X i p ε) :
    monitor T (X*P) (2*m) - monitor T (X*P) (2*n) ≤
      p*remainder m + (((n-m:ℕ):ℝ)+2)*ε/2 := by
  have ha := full_sum h hm hn hp hc hr ht
  have hb := abs_le.mp (side h (hr m hn) hp (ht m hn))
  have hd := abs_le.mp (side h (hr n le_rfl) hp (ht n le_rfl))
  have hn' := hm.trans_le hn
  have hh : Trinomial.back n ≤ √2 * drop n := by
    have hv : (1:ℝ) < n := by exact_mod_cast hn'
    have hs : √((n:ℝ)-1) ≤ n := (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
    have hg : 1 ≤ √(2:ℝ) := Real.one_le_sqrt.mpr (by norm_num)
    unfold drop
    refine (back_upper hn'.le).trans ?_
    have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
      (Real.sqrt_pos.mpr (by linarith : 0 < (n:ℝ)-1)) hs
    rw [show (5:ℝ)/12 / (n:ℝ) = (5/12:ℝ) * (1/n) by ring]
    calc
      _ ≤ 5/6 * (1/√((n:ℝ)-1)) := mul_le_mul (by norm_num) he (by positivity) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hg
  unfold remainder
  linarith only [ha,hb.2,hd.1,mul_le_mul_of_nonneg_left hh hc]

end Diffusion

end Kondo
