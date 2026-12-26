module

public import Kondo.JointScale

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Joint

open Real Diffusion Infra Trinomial

variable {V : Type} [Fintype V] [DecidableEq V]
  {K U : V → V → ℝ} {T : Matrix V V ℝ} {e τ η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {m : ℕ} {A D C c I b g q a u v r ε : ℝ}

def slope (A D c g a : ℝ) :=
  √((1/(6*a)+32*a)*((A-D)/4+D*c+0.02606*exchangeErrorScale g))

theorem minimum (hg : 0 < g) (ha : 0 < a) (hD : 0 < D) (hA : D ≤ A)
    (hc : 0 < c) (hC : c ≤ C) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (h : C-√C*I ≤ b+slope A D C g a*r) :
    c-√c*I ≤ b+slope A D c g a*r := by
  have hn : 0 ≤ exchangeErrorScale g := by unfold exchangeErrorScale; positivity
  have he (x : ℝ) : slope A D x g a =
      √((1/(6*a)+32*a)*((A-D)/4+0.02606*exchangeErrorScale g)+(1/(6*a)+32*a)*D*x) := by
    unfold slope
    congr 1
    ring
  rw [he] at h ⊢
  have ht := sub_nonneg.mpr hA
  exact scale hc hC hb (by positivity) (by positivity) hr h

theorem reduce (hg : 0 < g) (ha : 0 < a) (hD : 0 < D) (hA : D ≤ A)
    (hc : 0 < c) (hC : c ≤ C) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hq : 0 < q) (hε : 0 < ε) (hm : 1 < m)
    (h : C-√C*I-(0.05328*exchangeErrorScale g+ε)/(q*D) ≤ u + r/4)
    (hv : A*(u-b) ≤ slope A D C g a * Diffusion.remainder m + 2*penalty g a + a/32 + ε) :
    c-√c*I-(0.05328*exchangeErrorScale g+ε)/(q*D)-r/4-
      (slope A D c g a * rem m+2*penalty g a+a/32+ε)/A ≤ b := by
  have hp := hD.trans_le hA
  have hn : 0 ≤ exchangeErrorScale g := by unfold exchangeErrorScale; positivity
  have hu : 0 ≤ penalty g a := by unfold penalty; positivity
  have hh := mul_le_mul_of_nonneg_left (rem_le hm) (show 0 ≤ slope A D C g a from sqrt_nonneg _)
  have ht : C-√C*I ≤ b + r/4 + (0.05328*exchangeErrorScale g+ε)/(q*D) +
      (2*penalty g a+a/32+ε)/A+slope A D C g a*(rem m/A) := by
    rw [← mul_div_assoc,add_assoc (_ + _ + _),← add_div,← sub_le_iff_le_add',le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left h hp.le,hv,hh]
  have h2 := minimum hg ha hD hA hc hC (by positivity) (div_nonneg (rem_nonneg m) hp.le) ht
  simp only [← mul_div_assoc,add_div] at h2 ⊢
  linarith only [h2]

end Joint

end Kondo
