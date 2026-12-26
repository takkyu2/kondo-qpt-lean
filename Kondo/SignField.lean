module

public import Kondo.SignDrift
public import Kondo.SignJoint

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

omit [Fintype S] [Fintype I] [DecidableEq I] in
theorem onDiag_jump (F : S → Duo I) : onDiag F = jump id F := by
  ext ⟨s,x⟩ ⟨t,y⟩
  simp only [onDiag,jump,of_apply,id_eq,eq_comm]

theorem drift_wave (A : Bits V → Mat V) (X : ArrayM V) (s : Bits V) (z : Electron V) :
    (onDiag (fun t => drift (A t) (A t)) *ᵥ unpackM X) (s,z) =
      (A s * X s + X s * (A s)ᵀ) z.1 z.2 := by
  rw [onDiag_jump,jump_act]
  exact congrFun (drift_action (A s) (A s) (X s)) z

theorem iso_H (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (g u : ℝ) :
    iso (Sectors.relabel o hp.1) (H o J g u) =
      onDiag (fun s => drift (Fold.side o J g u s) (Fold.side o J g u s)) - interaction o g u := by
  apply iso_eq
  intro v
  funext ⟨s,z⟩
  change unpackM (wave o η (H o J g u *ᵥ v)) (s,z) =
    (_ *ᵥ unpackM (wave o η v)) (s,z)
  rw [wave_H ho hp,sub_mulVec,Pi.sub_apply,drift_wave,side_symm _ _ _ hj]
  simp only [interaction,add_mulVec,Matrix.sum_mulVec,smul_mulVec,Pi.add_apply,
    Pi.smul_apply,Finset.sum_apply,jump_wave,Fold.occ_trans,id_eq]
  change (Fold.action o J g u (wave o η v) s) z.1 z.2 = _
  simp only [Fold.action,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,
    swapTerm,repel,smul_eq_mul]
  ring

end SpinSign

end Kondo
