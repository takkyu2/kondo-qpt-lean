module

public import Kondo.MeshRepresent
public import Kondo.TableIdentity

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open Gas
variable {I : Type} [Fintype I] [DecidableEq I] {A C : Matrix I I ℝ}
  {s dt β : ℝ}

theorem low_bound (hd : 0 < dt) (hb : 0 < β) (h : schur A ≤ 8064*β) (o : Bool) (i : I) :
    dt * (∑ j, |orientKernel (raw dt A) o i j|) ≤ 8192*β := by
  have hc : schur A ≤ 8192*β := h.trans (by linarith only [hb])
  cases o
  · simp only [orientKernel,Bool.false_eq_true,↓reduceIte,raw,abs_div,abs_of_pos hd,
      ← Finset.sum_div,mul_div_cancel₀ _ hd.ne']
    exact (schur_row A i).trans hc
  simp only [orientKernel,↓reduceIte,raw,abs_div,abs_of_pos hd,← Finset.sum_div,mul_div_cancel₀ _ hd.ne']
  exact (schur_col A i).trans hc

theorem slot_sum {V : Type} [Fintype V] {n : ℕ} (f : Slot V n → ℝ) (y : V) :
    ∑ j ∈ slots Prod.snd y, f j = ∑ j : Fin n, f (j,y) := by
  simp [slots,Finset.sum_filter,Fintype.sum_prod_type]

end Mesh

end Kondo
