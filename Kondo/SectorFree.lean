module

public import Kondo.SectorFreeze

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Sectors

open Fold Choi Thermo

variable {V S E : Type} [Fintype V] [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E]
  {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {u T : ℝ}

theorem separate (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (u : ℝ) (hb : ActsSpin o η B) (hs : Bᵀ = B) (T : ℝ) :
    free (H o J 0 u+B) T =
      free (H o J 0 u) T + free B T + T * Real.log (trace (1 : Op V)) := by
  have ha := H_trans o J 0 u hj
  have hh := congrArg Real.log (factor ho hp u hb T)
  have ht : 0 < trace (1 : Op V) := by rw [trace_one]; positivity
  rw [Real.log_mul (positive (by rw [transpose_add,ha,hs]) T).ne' ht.ne',
    Real.log_mul (positive ha T).ne' (positive hs T).ne'] at hh
  unfold free
  linarith only [congrArg (fun z => T*z) hh]

theorem scaled (A : Op V) (T : ℝ) {c : ℝ} (hc : 0 < c) :
    free (c • A) T = c * free A (T/c) := by
  rw [free,free,heat,heat,smul_smul,show -1/T*c = -1/(T/c) by rw [div_div_eq_mul_div];ring]
  field_simp

theorem reference (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (K : V → V → ℝ) (u T : ℝ) {c : ℝ} (hc : 0 < c) :
    free (H o J 0 u+c • rkky K η) T =
      free (H o J 0 u) T + c*free (rkky K η) (T/c) + T * Real.log (trace (1 : Op V)) := by
  rw [separate ho hj hp u ((ActsSpin.on_rkky o hp.1 K).scale c)
    (by rw [transpose_smul,rkky_trans]),scaled _ T hc]

end Sectors

end Kondo
