module

public import Kondo.RevLocal
public import Kondo.RevOff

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

theorem Size.edge_low (h : Size L d) (x : Honey L) (a : Fin 3) :
    0.01949 ≤ freeK (honeyJ L) d (honeyStep x a) x := by
  have ht := h.pole_low (series_int _ (v := shift) (fun i => w_int (i+1)) 160)
    (odd_cap (L+3)) (fun _ hs => (adjacent_poly x a (by decide : 1 ≤ 160) hs).1)
  rw [odd_integral] at ht
  have hv := h.box
  have hu := (odd_val (by omega : 160 < L+3)).1
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [ht,pi_gt_three,h.cap,mul_le_mul_of_nonneg_left hu pi_pos.le]

theorem Size.edge_high (h : Size L d) (x : Honey L) (a : Fin 3) :
    freeK (honeyJ L) d (honeyStep x a) x ≤ 0.01959 := by
  let m := (L+3)/2
  obtain ⟨h1,_,h3⟩ := h.half (m := m) rfl
  have ht := h.pole_high (series_int _ (v := shift) (fun i => w_int (i+1)) (2*m))
    (series_nn (delta_nn (L+3)) (fun i s => (w_pos (i+1) s).le) (2*m))
    (fun _ hs => (adjacent_poly x a (by omega : 1 ≤ m) hs).2)
  rw [odd_integral] at ht
  have hv := h.box
  have hu := odd_max (by omega : 160 ≤ 2*m) (by omega : 160 < L+3)
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [ht,h3,pi_gt_three,mul_le_mul_of_nonneg_left hu pi_pos.le]

end Reverse

end Kondo
