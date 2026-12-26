module

public import Kondo.CoilPrice

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Coil

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d : ℝ} {u a : ℂ}

variable {b : ℕ → ℝ} {f : ℕ → ℕ} {x y r t : ℕ} {R : ℝ}

def stop (b : ℕ → ℝ) (m n : ℕ) := if n < m then b n else 0

theorem Start.stop_eq (h : Start b f) (hm : 160 ≤ m) : Start (stop b m) f := by
  intro n hn
  rw [stop,ite_eq_left (by omega),h n hn]

theorem Start.pos (h : Start b f) (hn : n < 160) : 0 ≤ b n := by
  rw [h n hn,val]
  positivity

theorem nn_conv (h : ∀ i, 0 ≤ b i) (n : ℕ) : 0 ≤ conv b n :=
  sum_nonneg fun _ _ => mul_nonneg (h _) (h _)

theorem tailA (hb : ∀ i, 0 ≤ b i) (hR : 0 ≤ R) (hu : ∀ i, b i ≤ R*mom N i)
    (hn : 160 ≤ n) (hv : n ≤ N) (hw : 161 < N) :
    bill b feeA n ≤ bill b feeA 160+R^2*0.0225/24 := by
  have he :
      bill b feeA n - R^2*evenSum N n/24 ≤
      bill b feeA 160 - R^2*evenSum N 160/24 := by
    clear hv
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have hx : conv b i ≤ R^2*conv (mom N) i := by
        rw [conv,conv,Finset.mul_sum]
        refine sum_le_sum fun j _ => (mul_le_mul (hu j) (hu (i-j)) (hb _) (mul_nonneg hR (mom_nn _ _))).trans_eq ?_
        ring
      have ht := mul_le_mul_of_nonneg_right hx
        (show 0 ≤ wall i/(i+1:ℝ) by have := wall_pos i; positivity)
      unfold bill evenSum at *
      rw [sum_range_succ,sum_range_succ _ i,feeA]
      linarith only [ht,ih]
  have hh := even_tail hn hv hw
  have hx : evenSum N n ≤ evenSum N 160+0.0225 := by
    linarith only [hh,wall_cap,wall_pos n]
  linarith only [he,mul_le_mul_of_nonneg_left hx (sq_nonneg R)]

end Coil

end Kondo
