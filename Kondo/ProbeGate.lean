module

public import Kondo.GasOrder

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

/-- Two measurement outcomes, written as (C±S)/√2. -/
structure Gate (V : Type) [Fintype V] where
  C : Op V
  S : Op V
  left : Cᵀ = C
  right : Sᵀ = S
  unit : C*C + S*S = 1

namespace Gate

variable (G : Gate V)

def fixes (P : Op V) := Commute G.C P ∧ Commute G.S P

def avg (P : Op V) := G.C*P*G.C + G.S*P*G.S
def gain (X : Op V) := G.C*X*G.S + G.S*X*G.C
def tax (A : Op V) := G.avg A - A
def net (A X : Op V) := G.gain X - G.tax A

theorem constant (h : G.fixes P) : G.avg P = P := by
  rw [avg,h.1.eq,h.2.eq,mul_assoc,mul_assoc,← mul_add,G.unit,mul_one]

theorem plus (P X : Op V) :
    (G.C+G.S)ᵀ * (P+X) * (G.C+G.S) + (G.C-G.S)ᵀ * (P-X) * (G.C-G.S) =
      (G.avg P + G.gain X) + (G.avg P + G.gain X) := by
  rw [transpose_add,transpose_sub,G.left,G.right]
  unfold avg gain
  noncomm_ring

theorem cell (h : G.fixes P) (hp : Below (P+X) A) (hn : Below (P-X) A) :
    Below (P+G.net A X) A := by
  have ht := (hp.congr (G.C+G.S)).add (hn.congr (G.C-G.S))
  have ha := G.plus A 0
  simp only [add_zero,sub_zero,gain,mul_zero,zero_mul] at ha
  rw [G.plus,G.constant h,ha] at ht
  intro v
  have hv := ht v
  simp only [net,tax,add_mulVec,dotProduct_add,sub_mulVec,dotProduct_sub] at hv ⊢
  linarith only [hv]

theorem tax_of (h : G.fixes (A-D)) : G.tax A = G.tax D := by
  have he := G.constant h
  unfold avg at he
  simp only [mul_sub,sub_mul] at he
  unfold tax avg
  linear_combination (norm := abel) he

end Gate

theorem evaluate (h : Below A B) (hω : State ω) : ω A ≤ ω B := by
  have ht : Below Aᵀ Bᵀ := by
    intro v
    rw [dotProduct_mulVec,dotProduct_mulVec,← mulVec_transpose,← mulVec_transpose,
      transpose_transpose,transpose_transpose,dotProduct_comm _ v,dotProduct_comm _ v]
    exact h v
  have he := (h.add ht).states (by simp [add_comm]) (by simp [add_comm]) hω
  rw [map_add,map_add,hω.2.1,hω.2.1] at he
  linarith only [he]

end Probe

end Kondo
