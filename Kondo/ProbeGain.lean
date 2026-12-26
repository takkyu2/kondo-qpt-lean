module

public import Kondo.ProbeTax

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

variable {Y : Op V} {δ : ℝ}

theorem gain_bound (G : Gate V) (hc : Cap (G.C - 1) (t^2*k^2))
    (hs : G.S = t • B) (hb : Cap B k) (hB : Bᵀ = B) (hx : Cap X q)
    (hxy : Cap (X-Y) δ) (hy : Yᵀ = Y) (hω : State ω) :
    2*t^2*ω (Y*B) ≤ ω (G.gain (t • X)) + 2*t^4*k^3*q + 2*t^2*δ*k := by
  have hl := (hc.mul hx).mul hb
  have hr := (hb.mul hx).mul hc
  have hd := ((hxy.mul hb).add (hb.mul hxy))
  have hu := (((hl.add hr).add hd).scale (t^2)).mean hω
  have h1 : (G.C-1)*X*B + B*X*(G.C-1) + ((X-Y)*B+B*(X-Y)) =
      G.C*X*B+B*X*G.C-(Y*B+B*Y) := by noncomm_ring
  have h2 := hω.2.1 (Y*B)
  rw [transpose_mul,hB,hy] at h2
  rw [h1,map_smul,smul_eq_mul,map_sub,map_add (f := ω) (Y*B),h2,
    abs_of_nonneg (sq_nonneg t)] at hu
  simp only [Gate.gain,hs,mul_smul_comm,smul_mul_assoc,smul_smul,← smul_add,map_smul,smul_eq_mul]
  linarith only [(abs_le.mp hu).1]

end Probe

end Kondo
