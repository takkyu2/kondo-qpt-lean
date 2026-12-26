module

public import Kondo.PhysLeg

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold Clifford Mirror

variable {W : Type} [Fintype W]

def bid (t : ℝ) (v : W → ℝ) (i : Label W) := t * strengths v i

theorem bid_cost (t : ℝ) (v : W → ℝ) :
    (∑ i : Label W, (bid t v i)^2) = 4 * t^2 * ∑ j, (v j)^2 := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,bid,strengths,legSign,sig,
      Bool.false_eq_true,↓reduceIte]
    ring

def payload (v : Bool → W → ℝ) (b : Bool) := strengths (v b)

omit [Fintype W] in
theorem cover_formula {t : ℝ} (ht : 0 < t) (d : W → ℝ) (hd : ∀ i, 0 ≤ d i)
    (v : Bool → W → ℝ) (k : W → ℝ) (a b : Bool) :
    covers (bid t k) (rates t (fun i : Label W => Real.sqrt (d i.1))) (payload v) a b =
    strengths (fun i => v a i + orient (k i) a b * d i) := by
  funext i
  simp only [covers,bid,payload,strengths,rates,Real.sq_sqrt (hd _)]
  cases a <;> cases b <;> simp [orient] <;> field_simp

end Pulse

end Kondo
