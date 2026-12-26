module

public import Kondo.ShearStack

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

structure Weighs (U : T → Matrix I I ℝ)
    (W : (T → ℝ) → Finset T → Matrix I I ℝ) : Prop where
  init : ∀ v, W v ∅ = 1
  ins : ∀ v i s, i ∉ s → W v (insert i s) = tag (U i) (v i) * W v s

def covers (x t : T → ℝ) (v : Bool → T → ℝ) (a b : Bool) (i : T) :=
  v a i + orient (x i) a b * t i

variable {U : T → Matrix I I ℝ} {W : (T → ℝ) → Finset T → Matrix I I ℝ}

omit [Fintype T] in
theorem many (h : Exterior U) (hw : Weighs U W)
    (x t : T → ℝ) (v : Bool → T → ℝ) (ht : ∀ i, 0 ≤ t i) (s : Finset T) :
    Choi.Good (fun a b => (∏ i ∈ s, amp (x i) a b) •
      ((exp (∑ i ∈ s, link U t i))ᵀ *
        (W (covers x t v a b) s ⊗ₖ W (covers x t v b a) s) * exp (∑ i ∈ s, link U t i))) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty,one_smul,Finset.sum_empty,exp_zero,transpose_one,
      hw.init,one_kronecker_one,one_mul] using (Choi.Good.one (I := I) (D := Bool))
  | @insert i s hi ih =>
    have he := (one_channel (h.nil i) (fun a => v a i) (x i) (ht i)).mul ih
    convert he using 1
    funext a b
    let Z := fun u => W (covers x t v a b) u ⊗ₖ W (covers x t v b a) u
    have hz : Z ∅ = 1 := by simp only [Z,hw.init,one_kronecker_one]
    have hs (j : T) (u : Finset T) (hj : j ∉ u) :
        Z (insert j u) = duoTag U (covers x t v a b) (covers x t v b a) j * Z u := by
      simp only [Z,hw.ins _ j u hj,duoTag,mul_kronecker_mul]
    have hstep := h.step (t := t) Z hz hs hi
    dsimp only [Z] at hstep
    rw [hstep,Finset.prod_insert hi,smul_mul_assoc,mul_smul_comm,smul_smul]
    rfl

end Pulse

end Kondo
