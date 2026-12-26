module

public import Kondo.ShieldMirror
public import Kondo.TrailFinal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

open Mirror
variable {η f b c : V → ℝ} {t ε : ℝ}

theorem press_young (m : Mild o J g u a) (hf : faint f) (hε : 0 < ε) :
    press o J g u a f ≤ -a * minEnergy (H o J g u) + ε/2 * Fintype.card V +
      (72/ε)*∑ i, (f i)^2 := by
  have hh (i : V) : 12*|f i| ≤ ε/2 + (72/ε)*(f i)^2 := by
    have hi := sq_nonneg (ε-12*|f i|)
    field_simp
    nlinarith only [hi,sq_abs (f i)]
  have hl := sum_le_sum (s := univ) fun i _ => hh i
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum] at hl
  have he := press_field m hf
  rw [press_zero m] at he
  linarith only [hl,he]

theorem price_low (m : Mild o J g u a) (hp : bipartite J η) (hs : sparse J)
    (hf : calm f) (hε : 0 < ε) :
    a * minEnergy (H o J g u) ≤ price o J η g u a f + ε/2 * Fintype.card V +
      (216/ε)*edges J f := by
  have he := press_young m (hf.twisted hp hs) hε
  have hl := mul_le_mul_of_nonneg_left (twist_sq hp hs f) (by positivity : 0 ≤ 72/ε)
  have hp' : 0 ≤ edges J f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  unfold price
  have h : 0 ≤ 1/a^2 * edges J f := by positivity
  linear_combination he + hl + h/4

end Growth

end Kondo
