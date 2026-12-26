module

public import Kondo.RadialNumbers
public import Kondo.JointMinimum

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Neel

open Real DOS Reverse Readout Diffusion Trinomial

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {e τ η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {C D A N L' P b y m r v a u d g δ ε : ℝ} {L : ℕ}

theorem upper (hC : 0.08535 ≤ C) (hD : D ≤ 0.1342) (hk : A-D ≤ 0.09106)
    (hg : exchangeErrorScale g ≤ 0.00008) :
    Joint.slope A D C g (1/256) ≤ 1.211+2.4*(C-0.08535) := by
  have hp : 0 ≤ 1.211+2.4*(C-0.08535) := by linarith
  rw [Joint.slope,sqrt_le_left hp]
  norm_num
  linarith only [hk,hg,hC,mul_le_mul_of_nonneg_right hD (by linarith : 0 ≤ C),
    sq_nonneg (C-0.08535)]

theorem numbers (ha : 0.22384 ≤ A) (hd : 0.13278 ≤ D) (hd' : D ≤ 0.1342)
    (hk : A-D ≤ 0.09106) (hg : exchangeErrorScale g ≤ 0.00008) (hC : 0.08535 ≤ C) :
    let a := (1:ℝ)/256
    let ε := (1:ℝ)/10000000000
    let v := Joint.slope A D C g a
    0.0026 ≤ (C+0.075)/1.3-√C*0.31231-(0.05328*exchangeErrorScale g+ε)/(0.00225*D)-
      0.000135/4-(v*Joint.rem 54000+2*penalty g a+a/32+ε)/A := by
  intro a ε v
  have ha' : 0 < A := by linarith
  have hD : 0 < D := by linarith
  have h3 : √C ≤ 0.2922+1.72*(C-0.08535) := by
    rw [sqrt_le_left (by linarith)]
    linarith only [hC,sq_nonneg (C-0.08535)]
  have h5 : (0.05328*exchangeErrorScale g+ε)/(0.00225*D) ≤ 0.014268 := by
    rw [div_le_iff₀ (by positivity)]
    unfold ε
    linarith
  have h6 : (v*Joint.rem 54000+2*penalty g a+a/32+ε)/A ≤ 0.01513+0.028*(C-0.08535) := by
    rw [div_le_iff₀ ha']
    have hv : v ≤ 1.211+2.4*(C-0.08535) := upper hC hd' hk hg
    unfold penalty a ε
    linarith only [hg,hC,mul_le_mul_of_nonneg_left ha
      (show 0 ≤ 0.01513+0.028*(C-0.08535) by linarith),
      mul_le_mul hv Radial.tail_small (Joint.rem_nonneg 54000) (by linarith)]
  norm_num at h3 h5 h6 ⊢
  linarith only [hC,h3,h5,h6]

end Neel

end Kondo
