module

public import Kondo.BitScale
public import Kondo.AllCuts

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Clifford Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {J L : V → V → ℝ} {η f b c : V → ℝ} {σ : W → ℝ}

def merit (p C Z : ℝ) := Real.exp (-(p*C)/2) * Z^2

theorem merit_avg {p C A B S X Y Z : ℝ} (he : A + B = 2*C - 4*S)
    (ht : X^2 ≤ Real.exp (p*S) * (Y*Z)) :
    2 * merit p C X ≤ merit p A Y + merit p B Z := by
  have hab : merit p C X ≤ Real.exp (-(p*A)/4) * Y * (Real.exp (-(p*B)/4) * Z) := by
    apply le_trans (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)
    rw [← mul_assoc,← Real.exp_add,mul_mul_mul_comm (Real.exp _ ) Y,← Real.exp_add]
    rw [show -(p*C)/2 + p*S = -(p*A)/4 + -(p*B)/4 by
      linear_combination (p/4)*he]
  have hm (a u : ℝ) : merit p a u = (Real.exp (-(p*a)/4) * u)^2 := by
    rw [merit,mul_pow,pow_two (Real.exp _),← Real.exp_add]
    ring_nf
  rw [hm A,hm B]
  linarith only [hab,sq_nonneg (Real.exp (-(p*A)/4) * Y - Real.exp (-(p*B)/4) * Z)]

variable (hw : Wall L η l r σ) (hs : ∀ i j, L i j = L j i)

include hw hs in
theorem split_cost (hd : Mirror.duplicate l r f b c) :
    edges L b + edges L c = 2 * edges L f - 4 * acrossCost L l r f := by
  have hb := hw.no_cross (f := b) (fun i => (hd.1 i).trans (hd.2.1 i).symm)
  have hc := hw.no_cross (f := c) (fun i => (hd.2.2.1 i).trans (hd.2.2.2 i).symm)
  simp only [hw.edge_sum hs,hb,hc,show b ∘ l = f ∘ l from funext hd.1,
    show b ∘ r = f ∘ l from funext hd.2.1,show c ∘ l = f ∘ r from funext hd.2.2.1,
    show c ∘ r = f ∘ r from funext hd.2.2.2]
  ring

end Pulse

end Kondo
