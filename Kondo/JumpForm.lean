module

public import Kondo.WallSite

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

open Mirror

variable {W : Type} [Fintype W] {X P Q : Op W} {d : W → ℝ}

def act (d : W → ℝ) (A B X : Op W) := A * X + X * Bᵀ - jump d X

theorem jump_pair (X : Op W) (d : W → ℝ) :
    pair X (jump d X) = ∑ i, ∑ s, d i *
      (pair X ((line i s)ᵀ * X * (line i s)ᵀᵀ) + pair X (line i s * X * (line i s)ᵀ)) := by
  simp only [pair,jump,exchangeEdge,Finset.mul_sum,mul_smul_comm,mul_add,trace_sum,
    trace_smul,trace_add,smul_eq_mul,transpose_transpose]

theorem joint (h : Polar X P Q) (hd : ∀ i, 0 ≤ d i) :
    2 * pair X (jump d X) ≤ pair P (jump d P) + pair Q (jump d Q) := by
  rw [jump_pair,jump_pair,jump_pair,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [mul_left_comm,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hd i)
  linarith only [h.cross (line i s) (line i s),h.cross (line i s)ᵀ (line i s)ᵀ]

theorem form (d : W → ℝ) (A B X : Op W) :
    pair X (act d A B X) =
      pair X (A * X) + pair X (X * Bᵀ) - pair X (jump d X) := by
  simp only [act,pair,mul_sub,mul_add,trace_sub,trace_add]

theorem split_energy (h : Polar X P Q) (hd : ∀ i, 0 ≤ d i) (A B : Op W) :
    pair P (act d A A P) + pair Q (act d B B Q) ≤
      2 * pair X (act d A B X) := by
  rw [form,form,form,h.left_eq,h.right_eq,(Polar.self h.left).right_eq A,
    (Polar.self h.right).right_eq B]
  linarith only [joint h hd]

end Clifford

end Kondo
