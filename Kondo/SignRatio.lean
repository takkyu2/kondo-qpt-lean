module

public import Kondo.SignCauchy
public import Kondo.SignSelect
public import Kondo.SignHeat

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace SpinSign

open Choi Fold Sectors

variable {V S I : Type} [Fintype V] [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
  {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u T x : ℝ}

theorem ratio {P : Whole S (Bits V)} (h : Preserves P) :
    trace P ≤ (Fintype.card V + 1 : ℝ) * trace (P * onDiag (fun _ => mask V)) := by
  have he (Q : Whole S (Bits V)) : trace Q = ∑ s, trace (blockAt Q s s) := by
    rw [Matrix.trace,Fintype.sum_prod_type]
    rfl
  rw [he,he,Finset.mul_sum]
  refine sum_le_sum fun s _ => ?_
  have hd : blockAt (P * onDiag (fun _ => mask V)) s s = blockAt P s s * mask V := by
    rw [block_mul]
    simp [block_diag]
  rw [hd]
  exact block_ratio (h s s)

theorem bound (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) :
    partitionQ (H o J g u) T false ≤
      (Fintype.card V + 1 : ℝ) * partitionQ (H o J g u) T true := by
  have h := ratio (thermal ho hj hp hg hu ht)
  rw [← canonical o hp.1,← map_mul,iso_trace,iso_trace] at h
  simpa only [partitionQ,selectQ,Bool.false_eq_true,↓reduceIte,mul_one] using h


end SpinSign

end Kondo
