module

public import Kondo.TimeCenter

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {T D V : Type} [DecidableEq T] [DecidableEq D] [Fintype D] [Fintype V]
  {o : T → ℕ} {C : T → D → ℝ → Op V} {w : T → ℝ}
  {A : Finset T} {i : T} {S R : Finset (T × D × D)}

open Pulse Choi Fold

theorem single_order (o : T → ℕ) {F : T → ℝ → Op V}
    (i : T) (s : ℝ) :
    ordered o F {i} s = ∫ x in s..1, F i x := by
  rw [ordered_eq,ite_eq_right (singleton_ne_empty _)]
  simp [flux,lead,swapSign]

theorem moving_one (A : Op V) (o : V → ℕ) (a : ℝ) (j : Label V) :
    let p := ordering (Label V)
    oneGram (-A) (leg o) p (a/2) j =
      (a/2)^2 • mixedTerm p (moving (-A) (leg o) (a/2)) (moving (-A) (leg o) (a/2)) {j} := by
  let p := ordering (Label V)
  let C := moving (-A) (leg o) (a/2)
  have he : strip p (-A) (leg o) (a/2) (singleBit j) = (a/2) • ordered p C {j} := by
    have hd (x : ℝ) := (ordered_deriv (C := C) (moving_cont _ _ _) p {j} x).const_smul (a/2)
    refine end_unique (strip_first p (-A) (leg o) (a/2) j) hd ?_ ?_
    · intro x
      simp [flux,lead,swapSign,C]
    · have hn : singleBit j ≠ down (Label V) := by
        intro h
        have hx := congrFun h j
        simp [singleBit,down] at hx
      rw [strip_final _ _ _ _ _ hn,Pi.smul_apply]
      simp
  change oneGram _ _ p _ j = _
  rw [oneGram,singletonFlow,he,Pi.smul_apply,transpose_smul,smul_mul_assoc,mul_smul_comm,
    smul_smul,← sq]
  rfl

theorem moving_plane {A : Op V} (hA : Aᵀ = A) (o : V → ℕ) {a : ℝ} (ha : 0 < a)
    (f : V → ℝ) :
    let p := ordering (Label V)
    let G := moving (-A) (leg o) (a/2)
    ∑ i, ((1/4:ℝ) • strengths f) i • mixedTerm p G G {i} = plane A o a f := by
  have h := center_linear o hA a f
  apply (smul_right_injective (Op V) (pow_ne_zero 2 ha.ne'))
  dsimp only
  rw [← h,linearGram,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [moving_one]
  simp only [Pi.smul_apply,smul_eq_mul,smul_smul]
  congr 1
  ring

end Polymer

end Kondo
