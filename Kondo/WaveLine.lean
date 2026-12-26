module

public import Kondo.WaveBill
public import Kondo.WaveTax

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Infra

open Readout Real

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {η e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {D N C δ q d m r x y z : ℝ}

theorem line (hD : 0 < D) (hq : 0 < q) (hy : 0 ≤ y) (hm : 0 ≤ m)
    (hC : 0 ≤ C) (hr : r ≤ 4*(D*C)) :
    q*((D-y)*m) ≤ surplus y m r +
      q*D*(low q (y/D)*m + √C * bill q (y/D)) := by
  let d := y/D
  have hd : 0 ≤ d := by unfold d; positivity
  have he : D*d = y := mul_div_cancel₀ _ hD.ne'
  obtain ⟨hx,_,hf⟩ := adjust hq hd
  have hv := expense (r := r) hy hm hx
  have ht := factor hD hd hC hr
  rw [he] at ht
  have hu := mul_le_mul_of_nonneg_left ht hx
  have hp : q*D*(1-d)*m ≤ q*D*(low q d+takePart q d)*m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (split hq hd)
      (by positivity)) hm
  have hw : y*(knob q d-knob q d^2/2)*m = q*D*takePart q d*m := by
    rw [← he, mul_assoc D,hf]
    ring
  rw [hw] at hv
  have hc : q*D*(√C * bill q d) = knob q d*(D*√C*√d) := by
    unfold bill
    field_simp
  rw [mul_add (q*D),hc]
  have ht' : q*D*(1-d)*m = q*((D-y)*m) := by rw [← he]; ring
  rw [ht'] at hp
  linarith only [hv,hu,hp]

end Infra

end Kondo
