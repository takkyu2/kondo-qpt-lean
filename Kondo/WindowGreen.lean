module

public import Kondo.WindowGreenCalc
public import Kondo.WindowResidue
public import Kondo.WindowConv

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Window

open Kondo.Cubic DOS Real Routes CWalk
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ} {u w f : Cube m → ℝ}

theorem zero_small (hm : 10^64 ≤ m) :
    τ (fun k : Cube m => if k=0 then 1 else 0) ≤ 1/10^10 := by
  rw [zero_freq,volume_eq]
  apply one_div_le_one_div_of_le (by positivity)
  have hn : (10000:ℝ) ≤ ((4*m+6:ℕ):ℝ) := by
    exact_mod_cast (show 10000 ≤ 4*m+6 by omega)
  exact le_trans (by norm_num : (10:ℝ)^10 ≤ 10000^3) (by gcongr)

theorem green (h : Size m d) :
    τ (fun k : Cube m => (1-p d k)⁻¹) ≤ 1.2535 := by
  let W (k : Cube m) := (1-Grid.profile k)⁻¹-1-Grid.profile k + 2*(if k=0 then 1 else 0 : ℝ)
  have hw : τ W ≤ 0.246501 := by
    simp only [W,add,sub,mul,const,profile_zero (by have := h.box; omega : 8 ≤ m)]
    have hh := Grid.green_bound h.box
    unfold Grid.green at hh
    linarith only [hh,zero_small h.box]
  have he (k : Cube m) : (1-p d k)⁻¹ ≤ 1+p d k + 0.98792*W k +
      (2*0.01208)*(r d k*Grid.profile k+W k)+(0.01208^2/0.98792)*(1-Grid.profile k)⁻¹ := by
    by_cases hk : k=0
    · subst k
      have h₁ : p d (0:Cube m) = 1 := (hat_zero _).trans (P_ok h).2.2
      have h₂ : r d (0:Cube m) = 1 := (hat_zero _).trans (residue h).2.2
      have h₃ : Grid.profile (0:Cube m) = 1 := by rw [Grid.profile_hat,hat_zero,(prob_ok m).2.2]
      norm_num [W,h₁,h₂,h₃]
    simp only [W,ite_eq_right hk,mul_zero,add_zero]
    exact inv_bound (Grid.profile_lt hk) (r_one h k) (decompose d k)
  have hv := mono he
  simp only [add,mul,const,M_zero h] at hv
  have hg := Grid.green_bound h.box
  unfold Grid.green at hg
  linarith only [hv,hg,hw,cross h]

end Window

end Kondo
