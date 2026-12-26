module

public import Kondo.MeanExp

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

open MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator

namespace Slab

variable {r : ℝ} {X : Op V}

theorem cauchy_product {f g : ℕ → Op V} (hf : HasSum f A) (hg : HasSum g B) :
    HasSum (fun n : ℕ => ∑ k ∈ range (n+1), f k * g (n-k)) (A*B) := by
  have hp : Summable (fun p : ℕ × ℕ => f p.1 * g p.2) :=
    summable_norm_iff.mp ((summable_norm_iff.mpr hf.summable).mul_norm
      (summable_norm_iff.mpr hg.summable))
  have hs := summable_sum_mul_antidiagonal_of_summable_mul hp
  have hh : Summable (fun n : ℕ => ∑ k ∈ range (n+1), f k * g (n-k)) := by
    exact hs.congr fun n => Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l => f k * g l) n
  rw [← hf.tsum_eq,← hg.tsum_eq,hf.summable.tsum_mul_tsum_eq_tsum_sum_range hg.summable hp]
  exact hh.hasSum

omit [Fintype V] in
theorem tr_sum {f : ℕ → Op V} (hf : HasSum f A) :
    HasSum (fun n => (f n)ᵀ) Aᵀ :=
  hf.map (Matrix.transposeAddEquiv (Config V) (Config V) ℝ).toAddMonoidHom
    (show Continuous (fun X : Op V => Xᵀ) by fun_prop)

end Slab

end Kondo
