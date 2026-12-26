module

public import Kondo.ShearMany
public import Kondo.ChoiPow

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

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem reverse {F : A → A → Duo I} (h : Choi.Good F) :
    Choi.Good (fun a b => (F a b)ᵀ) := by
  obtain ⟨K,hK,M,hM⟩ := h
  exact ⟨K,hK,fun a k => (M a k)ᵀ,fun a b => by
    simp only [hM,transpose_sum,dagger]⟩

def rates (t : ℝ) (q : T → ℝ) (i : T) : ℝ := t⁻¹ * (q i)^2

omit [Fintype I] [DecidableEq I] [DecidableEq T] in
theorem rate_sum (t : ℝ) (q : T → ℝ) (U : T → Matrix I I ℝ) :
    t⁻¹ • (∑ i, (q i • U i) ⊗ₖ (q i • U i)) = ∑ i, link U (rates t q) i := by
  simp only [rates,link,Finset.smul_sum,smul_kronecker,kronecker_smul,smul_smul,pow_two]

def march (J : T → Matrix I I ℝ) (L : Bool → Matrix I I ℝ)
    (P : Bool → Bool → Duo I) (t : ℝ) (a b : Bool) : Duo I :=
  exp (t • (drift (L a) (L b) + ∑ i, J i ⊗ₖ J i))*P a b

variable {U : T → Matrix I I ℝ} {W : (T → ℝ) → Finset T → Matrix I I ℝ}

theorem assemble (h : Exterior U) (hw : Weighs U W)
    (x q : T → ℝ) (v : Bool → T → ℝ) {t : ℝ} (ht : 0 < t)
    (F R : Bool → Bool → Duo I) (hr : Choi.Good R)
    (he : ∀ a b, F a b = exp (t⁻¹ • (∑ i, (q i • U i) ⊗ₖ (q i • U i))) * R a b) :
    Choi.Good (fun a b => (∏ i, amp (x i) a b) •
      ((F a b)ᵀ * (W (covers x (rates t q) v a b) univ ⊗ₖ
        W (covers x (rates t q) v b a) univ) * F a b)) := by
  have hn (i : T) : 0 ≤ rates t q i := by unfold rates; positivity
  have hg := many h hw x _ v hn univ
  convert ((reverse hr).mul hg).mul hr using 1
  funext a b
  simp only [he,rate_sum,transpose_mul,mul_assoc,mul_smul_comm,smul_mul_assoc]

end Pulse

end Kondo
