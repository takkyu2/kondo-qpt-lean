module

public import Kondo.ArrowSmall
public import Kondo.ShieldYoung

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Arrows

open Pulse Mirror Growth

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  {g u a t ε : ℝ} {f b c : V × V → ℝ}

theorem low (m : Mild o J g u a) (hp : bipartite J η) (hs : sparse J)
    (hf : Small f) (hε : 0 < ε) :
    a * minEnergy (H o J g u) ≤ debit o J η g u a f + ε/2 * Fintype.card V +
      (216/ε)*cost J f := by
  have he := press_young m (hf.faint hp hs) hε
  have hl := mul_le_mul_of_nonneg_left (source_sq hp hs f) (by positivity : 0 ≤ 72/ε)
  have hp' : 0 ≤ cost J f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  unfold debit
  have h : 0 ≤ 1/a^2 * cost J f := by positivity
  linear_combination he + hl + h/4

end Arrows

end Kondo
