module

public import Kondo.RevBound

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

variable {L : ℕ} {x y : Honey L}

def pole (x y : Honey L) (s : ℝ) := ‖freeR (honeyJ L) s y x‖^2

theorem pole_int (hd : 0 < d) (x y : Honey L) : IntegrableOn (pole x y) (Ioi d) :=
  tail_integrable honey_symm hd _ _

theorem pole_eq (x y : Honey L) (d : ℝ) :
    tails d (pole x y) = 2*freeK (honeyJ L) d y x := by
  unfold tails pole freeK freeTail
  norm_num
  ring

theorem Size.pole_low (h : Size L d) (hi : IntegrableOn f (Ioi 0))
    (hc : ∀ s, f s ≤ C) (he : ∀ s, 0 < s → f s ≤ pole x y s) :
    (∫ s in Ioi 0, f s) - d*C ≤ π * (2*freeK (honeyJ L) d y x) := by
  rw [← pole_eq]
  exact tails_lower h.pos (pole_int h.pos _ _) (fun _ _ => sq_nonneg _) hi
    (fun s _ => hc s) (fun s hs => he s (h.pos.trans hs))

theorem Size.pole_high (h : Size L d) (hi : IntegrableOn f (Ioi 0))
    (hn : ∀ s, 0 ≤ f s) (he : ∀ s, 0 < s → pole x y s ≤ f s + B/s^2) :
    π*(2*freeK (honeyJ L) d y x) ≤ (∫ s in Ioi 0, f s) + B/d + 0.00000025 := by
  have hx : ∀ s ∈ Ioc d (2*d), pole x y s ≤ 0.00000025/d :=
    fun s hs => (single_le_sum (f := fun i => pole x i s) (fun _ _ => sq_nonneg _)
      (mem_univ y)).trans (h.clip x s hs)
  rw [← pole_eq]
  exact (tails_upper h.pos (pole_int h.pos _ _) hx).trans
    (add_le_add_left (int_upper h.pos (pole_int h.pos _ _) hi hn
      (fun s hs => he s (h.pos.trans hs))) _)

theorem Size.half (h : Size L d) (hm : m = (L+3)/2) :
    160 ≤ m ∧ 2*m ≤ L+3 ∧ 2*mom (L+3) m/d ≤ 0.0000068 := by
  have hb := h.box
  have hu := (index_bounds (by omega : 160 ≤ m) (by omega : m < L+3) (by omega)).2
  have hh : (L:ℝ)+3 ≤ 2*(m+1:ℝ) := by exact_mod_cast (by omega : L+3 ≤ 2*(m+1))
  refine ⟨by omega,by omega,?_⟩
  rw [div_le_iff₀ h.pos]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m+1:ℝ))
  linarith only [hu,h.large,mul_le_mul_of_nonneg_right hh h.pos.le]

end Reverse

end Kondo
