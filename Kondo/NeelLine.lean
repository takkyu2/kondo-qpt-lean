module

public import Kondo.GullPrice
public import Kondo.WaveTax

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Neel

open Real Readout

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {e τ η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {C D A N L' P b y m r v a u d g δ ε : ℝ} {L : ℕ}

theorem shift_line (hD : 0 < D) (hy : 0 ≤ y) (hm : 0 ≤ m)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hv : v ≤ 4*(D*(C*r))) :
    0.00225*D*(Gull.share (y/D)*m) ≤ surplus y m v +
      0.00225*D*(Gull.bottom (y/D)*m+√C*(√r*Gull.cost (y/D))) := by
  let u := y/D
  have hu : 0 ≤ u := by unfold u; positivity
  have he : D*u = y := mul_div_cancel₀ _ hD.ne'
  obtain ⟨hx,_,hf⟩ := Gull.knob hu
  have hs := Infra.expense (r := v) hy hm hx
  have ht := Infra.factor hD hu (mul_nonneg hC hr) hv
  rw [he,Real.sqrt_mul hC] at ht
  have hw : y*(Gull.turn u-Gull.turn u^2/2)*m = 0.00225*D*Gull.take u*m := by
    rw [← he,mul_assoc D,hf]
    ring
  rw [hw] at hs
  have hh : Gull.share u ≤ Gull.bottom u + Gull.take u :=
    Infra.split (by norm_num : 0 < (0.00225:ℝ)/1.3) (by positivity : 0 ≤ u/1.3)
  have hp := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hm)
    (by positivity : 0 ≤ 0.00225*D)
  have hc : 0.00225*D*(√C*(√r*Gull.cost u)) = Gull.turn u * (D*(√C*√r)*√u) := by
    unfold Gull.cost
    norm_num
    ring
  rw [mul_add (0.00225*D),hc]
  linarith only [hs,hp,mul_le_mul_of_nonneg_left ht hx]

theorem share_sum {s : V → ℝ} (hD : 0 < D)
    (hm : (∑ i, s i) = N/4) (hb : (∑ i, (D-e i)*s i) = C*D*N) :
    (∑ i, Gull.share (e i/D)*s i) = (C+0.075)/1.3*N := by
  have hh (i : V) : Gull.share (e i/D)*s i =
      ((D-e i)*s i+0.3*D*s i)/(1.3*D) := by
    unfold Gull.share
    norm_num
    field_simp
    ring
  simp only [hh,← Finset.sum_div,sum_add_distrib,← Finset.mul_sum,hm,hb]
  norm_num
  field_simp
  ring

end Neel

end Kondo
