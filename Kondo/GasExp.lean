module

public import Kondo.GasControl
public import Kondo.GasTurn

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

theorem drive_inc {F D : ℝ → Op V} {Y : Op V} {k : ℝ} (hY : Yᵀ = Y)
    (hd : ∀ s, HasDerivAt F (D s) s)
    (h : ∀ s ∈ Set.Ioo (0:ℝ) 1, Below 0 ((2*s*k) • F s + tangent Y (F s) (D s))) :
    Below (drive Y k F 0) (drive Y k F 1) := by
  intro v
  let f := fun s => Pulse.pairing v v (drive Y k F s)
  have hm : MonotoneOn f (Set.Icc (0:ℝ) 1) := by
    have gg (s : ℝ) := (Pulse.pairing v v).hasFDerivAt.comp_hasDerivAt s
      (drive_deriv Y k s (hd s))
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s _ => (gg s).continuousAt.continuousWithinAt)
      (fun s _ => (gg s).hasDerivWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    have hh := ((h s hs).congr (turn Y s)).scale (Real.exp_pos (s^2*k)).le v
    simp only [turn_sym hY,mul_zero,zero_mul,smul_zero,zero_mulVec,dotProduct_zero] at hh
    exact hh
  exact hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one

theorem gas_exp (p : Pieces N w X) (d : Dilute N w q) (U : Finset T)
    (hs : ∀ s, (line X U s)ᵀ = line X U s) (hY : (first X U)ᵀ = first X U) :
    Below (exp (first X U)) (Real.exp (penalty N q U) • pack X U) := by
  have h := drive_inc hY (line_deriv X U) (line_form p d U hs hY)
  rwa [drive_zero _ _ (line_zero p _),drive_one,line_one] at h

end Polymer

end Kondo
