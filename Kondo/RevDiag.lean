module

public import Kondo.RevValues
public import Kondo.RevTail
public import Kondo.RevMass
public import Kondo.RevCap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

open DOS
variable {N : ℕ} [NeZero N]

open MeasureTheory Set Levels
variable {f h : ℝ → ℝ} {s d C B : ℝ}

variable {L : ℕ}

theorem even_max (hn : 160 ≤ n) (hv : n ≤ N) (hw : 161 < N) :
    evenSum N n ≤ 2.18516 := by
  linarith only [even_tail hn hv hw,(even_val (by omega : 160 < N)).2,wall_cap,wall_pos n]

theorem Size.diag_low (h : Size L d) (x : Honey L) :
    0.0901 ≤ freeK (honeyJ L) d x x := by
  have ht := h.pole_low (series_int _ raise_integrable 160) (even_cap (L+3))
    (fun _ hs => (onsite_poly x 160 hs).1)
  rw [even_integral] at ht
  have hv := h.box
  have hu := (even_val (by omega : 160 < L+3)).1
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [ht,pi_gt_three,h.cap,mul_le_mul_of_nonneg_left hu pi_pos.le]

theorem Size.diag_high (h : Size L d) (x : Honey L) :
    freeK (honeyJ L) d x x ≤ 0.09106 := by
  let m := (L+3)/2
  have ht := h.pole_high (series_int _ raise_integrable (2*m))
    (series_nn (mom_nn (L+3)) raise_nn (2*m)) (fun _ hs => (onsite_poly x m hs).2)
  rw [even_integral] at ht
  obtain ⟨h1,h2,h3⟩ := h.half (m := m) rfl
  have hv := h.box
  have hu := even_max (by omega : 160 ≤ 2*m) h2 (by omega)
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [ht,h3,pi_gt_three,mul_le_mul_of_nonneg_left hu pi_pos.le]

end Reverse

end Kondo
