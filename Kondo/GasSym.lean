module

public import Kondo.GasForm
public import Kondo.GasOrder
public import Kondo.SliceView

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {V : Type} [Fintype V] {M P D Y : Op V} {a b t : ℝ}

def tangent (Y P D : Op V) := (1/2:ℝ) • ((D - Y * P) + (D - P * Y))

theorem tangent_eq (Y P D : Op V) :
    tangent Y P D = D - (1/2:ℝ) • (Y * P + P * Y) := by
  unfold tangent
  module

theorem tangent_sym (hY : Yᵀ = Y) (hP : Pᵀ = P) (hD : Dᵀ = D) :
    (tangent Y P D)ᵀ = tangent Y P D := by
  simp [tangent,hY,hP,hD,add_comm]

theorem sym_deriv {F : ℝ → Op V} (h : HasDerivAt F D t) (hs : ∀ s, (F s)ᵀ = F s) :
    Dᵀ = D := by
  have he : HasDerivAt (fun x => (F x)ᵀ) Dᵀ t :=
    (Pulse.dag V).hasFDerivAt.comp_hasDerivAt t h
  simp_rw [hs] at he
  exact he.unique h

theorem tangential (hp : 0 < minEnergy P) (hP : Pᵀ = P) (hD : Dᵀ = D)
    (hY : Yᵀ = Y) (h : Relative (tangent Y P D) P b) (hb : 0 ≤ b) :
    Below 0 (b • P + tangent Y P D) := by
  apply below_of_states
  intro ω hω
  simpa using form_pos hp hP (tangent_sym hY hP hD) h hb hω

end Polymer

end Kondo
