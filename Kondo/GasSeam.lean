module

public import Kondo.GasErase
public import Kondo.GasCompare
public import Kondo.GasStatic

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {T : Type} [DecidableEq T] {N : T → Finset T} {w q : T → ℝ}
  {R S U : Finset T} {i : T} {b : ℝ}
variable {V : Type} [Fintype V] {X G : Finset T → Op V}

theorem pack_pos (p : Pieces N w X) (d : Dilute N w q) (U : Finset T)
    (hs : ∀ s, (line X U s)ᵀ = line X U s) : 0 < minEnergy (pack X U) := by
  simpa [line_one] using line_pos p d U hs (Set.right_mem_Icc.mpr zero_le_one)

omit [DecidableEq T] [Fintype V] in
theorem pack_sym (U : Finset T) (hs : ∀ s, (line X U s)ᵀ = line X U s) :
    (pack X U)ᵀ = pack X U := by simpa [line_one] using hs 1

/-- Deleting all insertions meeting a seam only charges those insertions.
Only the two endpoint polynomials have to be symmetric. -/
theorem erase_order (p : Pieces N w X) (d : Dilute N w q) (hu : S ⊆ U)
    (hS : ∀ s, (line X S s)ᵀ = line X S s) (hU : ∀ s, (line X U s)ᵀ = line X U s) :
    let c := Real.exp (3 * ∑ i ∈ U \ S, q i)
    Below (pack X U) (c • pack X S) ∧ Below (pack X S) (c • pack X U) := by
  exact ⟨Relative.order (fun v => (erase_many p d hu v).1) (Real.exp_pos _).le
    (pack_pos p d S hS) (pack_sym S hS) (pack_sym U hU),
    Relative.order (fun v => (erase_many p d hu v).2) (Real.exp_pos _).le
    (pack_pos p d U hU) (pack_sym U hU) (pack_sym S hS)⟩

theorem gas_price (p : Pieces N w X) (d : Dilute N w q) (U : Finset T)
    (hs : ∀ s, (line X U s)ᵀ = line X U s) (hY : (first X U)ᵀ = first X U)
    {k : ℝ} (hk : penalty N q U ≤ k) :
    Below (exp (first X U)) (Real.exp k • pack X U) :=
  (gas_exp p d U hs hY).trans
    ((Below.nonneg (pack_pos p d U hs)).price (Real.exp_le_exp.mpr hk))

end Polymer

end Kondo
