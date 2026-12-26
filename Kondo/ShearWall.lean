module

public import Kondo.ShearForm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology Set NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi

variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype T]

variable [DecidableEq T]

structure Stage (U : T → Matrix I I ℝ) (W : (T → ℝ) → Finset T → Matrix I I ℝ)
    (J : T → Matrix I I ℝ) (L : Bool → Matrix I I ℝ) (q : T → ℝ)
    (P : Bool → Bool → Duo I) : Prop where
  exterior : Exterior U
  weights : Weighs U W
  positive : Choi.Good P
  kill : ∀ i a b, (U i ⊗ₖ U i) * P a b = 0
  anti : ∀ i j, U i * J j = -(J j * U i)
  gate : ∀ a i, q i • (U i * L a - L a * U i) = J i

def layer (W : (T → ℝ) → Finset T → Matrix I I ℝ)
    (F : Bool → Bool → Duo I) (w : Bool → Bool → T → ℝ) (a b : Bool) :=
  (F a b)ᵀ * (W (w a b) univ ⊗ₖ W (w b a) univ) * F a b

variable {U J : T → Matrix I I ℝ} {W : (T → ℝ) → Finset T → Matrix I I ℝ}
  {L : Bool → Matrix I I ℝ} {q : T → ℝ} {P : Bool → Bool → Duo I}

theorem Stage.gram (h : Stage U W J L q P) (x : T → ℝ)
    (v : Bool → T → ℝ) {t : ℝ} (ht : 0 < t) :
    Choi.Good (fun a b => (∏ i, amp (x i) a b) •
      layer W (march J L P t) (covers x (rates t q) v) a b) := by
  have h0 (a b : Bool) : (∑ i, (q i • U i) ⊗ₖ (q i • U i))*P a b = 0 := by
    simp only [smul_kronecker,kronecker_smul,Finset.sum_mul,smul_mul_assoc,h.kill,smul_zero,sum_const_zero]
  have hu (i j : T) : (q i • U i) * (q j • U j) = -((q j • U j)*(q i • U i)) := by
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,h.exterior.skew i j,smul_neg,mul_comm (q i)]
  have hc (i j : T) : (q i • U i)*J j = -(J j*(q i • U i)) := by
    rw [smul_mul_assoc,mul_smul_comm,h.anti,smul_neg]
  have hl (a : Bool) (i : T) : (q i • U i)*L a-L a*(q i • U i) = J i := by
    rw [smul_mul_assoc,mul_smul_comm,← smul_sub,h.gate]
  obtain ⟨R,hr,he⟩ := factor _ J L P h.positive h0 hu hc hl ht
  exact assemble h.exterior h.weights x q v ht _ R hr he

end Pulse

end Kondo
