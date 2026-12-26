module

public import Kondo.ProbeGate
public import Kondo.SumIso

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Probe

open Kondo.Flow Polymer

variable {V I : Type} [Fintype V] {A B C D S X P H' : Op V}
  {a b t d k q : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

theorem gate_tax (G : Gate V) (D : Op V) :
    G.tax D + G.tax D = comm (G.C-1) (comm D (G.C-1)) + comm G.S (comm D G.S) := by
  have h := G.unit
  have hl := congrArg (fun P => P*D) h
  have hr := congrArg (fun P => D*P) h
  simp only [one_mul,mul_one,add_mul,mul_add,mul_assoc] at hl hr
  simp only [Gate.tax,Gate.avg,comm,mul_sub,sub_mul,mul_one,one_mul,mul_assoc]
  linear_combination (norm := abel) hl + hr

theorem tax_bound (G : Gate V) (hc : Cap (G.C - 1) (t^2*k^2)) (hs : G.S = t • B)
    (hD : Cap D d) (hω : State ω) :
    ω (G.tax D) ≤ t^2 * dirichlet D ω B + 2*t^4*k^4*d := by
  have he := congrArg ω (gate_tax G D)
  rw [map_add,map_add,hs,comm_smulR,comm_smul,comm_smulR,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul] at he
  have hu := (hc.commutator (hD.commutator hc)).mean hω
  simp only [dirichlet,Nat.cast_ofNat]
  linarith only [he,le_trans (le_abs_self _) hu]

end Probe

end Kondo
