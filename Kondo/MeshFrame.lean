module

public import Kondo.MeshSchur
public import Kondo.MeshMass

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {I : Type} [Fintype I] [DecidableEq I] {Ω D H C : Matrix I I ℝ}
  {s dt β : ℝ}

structure Frame (Ω D H : Matrix I I ℝ) (dt β : ℝ) : Prop where
  inv : ∀ {s : ℝ}, 0 < s → green Ω s * mass Ω s = 1
  soft : ∀ {s : ℝ}, 0 < s → schur (green Ω s) ≤ 1/s^2
  temp : ∀ {s : ℝ}, 0 < s → schur (green Ω s * Dᵀ) ≤ 12/s
  space : ∀ {s : ℝ}, 0 < s → schur (green Ω s * H) ≤ 36/s
  gap : ∀ {s : ℝ}, 0 < s → schur (green Ω s) ≤ 12*β/s
  hop : schur H ≤ 6
  sum : Ω = Dᵀ*D + H*H
  drift : Dᵀ + D = (-dt) • (Dᵀ * D)
  comm : H * D = D * H
  adj : Dᵀ * H = H * Dᵀ

theorem Frame.identity (p : Frame Ω D H dt β) (C : Matrix I I ℝ) :
    Ω*C = (Dᵀ+H)*((D+H)*C) + Dᵀ*(H*(dt • (D*C))) := by
  have he : Dᵀ*H + H*D = -(dt • (Dᵀ*(H*D))) := by
    rw [p.adj,← mul_add,p.drift,neg_smul,mul_neg,mul_smul_comm,← mul_assoc,p.adj.symm,mul_assoc]
  have hh : Dᵀ*H + H*D + dt • (Dᵀ*(H*D)) = 0 := by rw [he,neg_add_cancel]
  rw [p.sum]
  calc
    _ = (Dᵀ*D + H*H + (Dᵀ*H + H*D + dt • (Dᵀ*(H*D)))) * C := by rw [hh,add_zero]
    _ = _ := by
      simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,mul_assoc]
      abel

theorem Frame.expand (p : Frame Ω D H dt β) (C : Matrix I I ℝ) (hs : 0 < s) :
    C = green Ω s * (Ω*C) + s^2 • (green Ω s * C) := by
  have he := congrArg (fun A => A*C) (p.inv hs)
  simp only [mass,mul_add,mul_smul_comm,mul_one,add_mul,smul_mul_assoc,mul_assoc,one_mul] at he
  exact he.symm

end Mesh

end Kondo
