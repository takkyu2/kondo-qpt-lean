module

public import Kondo.LogScale

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

open Kondo.Flow Resp

variable {U : Matrix V V ℝ} {e y : V → ℝ} {m t : ℝ}

open Real

variable {a b d : ℝ} {x : V}

variable {η : V → ℝ}

variable {ℓ v : ℝ} {K : V → V → ℝ}

structure WeakBox (J : V → V → ℝ) (g ℓ : ℝ) : Prop extends Small g ℓ where
  col : ∀ i, qSq J i (g/20) ≤ 0.423*ℓ
  ker : ∀ i, kernelNorm J (g/20) i ≤ 0.372
  tail : ∀ i, tails (g/20) (fun v => qSq J i v / v) ≤ 0.080*ℓ^2

theorem Small.logcut (h : Small g ℓ) : log (g/20)⁻¹ = ℓ := by
  rw [inv_div,h.scale]

theorem Small.mid (h : Small g ℓ) : 0 < g/20 ∧ g/20 ≤ 1 := by
  constructor <;> linarith [h.pos,h.tiny]

theorem large_log (h : 18 ≤ ℓ) :
    (0.742*ℓ + 0.381/2*ℓ^2 + 0.7*(0.742+0.381*ℓ) + 1/2)/π ≤ 0.080*ℓ^2 := by
  rw [div_le_iff₀ pi_pos]
  linarith only [mul_le_mul_of_nonneg_left Real.pi_gt_d4.le (sq_nonneg ℓ),
    mul_le_mul_of_nonneg_right h (show 0 ≤ ℓ by linarith),h]

theorem honey_weak (L : ℕ) (h : Small g ℓ) (hv : 80000 ≤ ((L:ℝ)+3)*g) :
    WeakBox (honeyJ L) g ℓ := by
  have hh (x : Honey L) := honey_frequencies L (g/20) h.mid.1 h.mid.2 (by linarith) x
  dsimp only at hh
  simp only [h.logcut] at hh
  refine ⟨h,fun i => ?_,fun i => ?_,fun i => (hh i).2.2.trans (large_log h.low)⟩
  · linarith only [h.low,(hh i).1]
  linarith only [(hh i).2.1]

theorem cube_weak (M : ℕ) (h : Small g ℓ) : WeakBox (cubeJ M) g ℓ := by
  have hh (x : Cube M) := cube_integrals M (g/20) h.mid.1 h.mid.2 x
  simp only [h.logcut] at hh
  refine ⟨h,fun i => ?_,fun i => (hh i).1,fun i => ?_⟩
  · linarith only [cube_q i h.mid.1,h.low]
  refine (hh i).2.trans (le_trans (div_le_div_of_nonneg_right ?_ pi_pos.le) (large_log h.low))
  nlinarith only [h.low,sq_nonneg (ℓ-18)]

end DOS

end Kondo
