module

public import Kondo.TimeRow
public import Kondo.QuadDress
public import Kondo.TimeEven

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Pulse Kondo.Flow MeasureTheory

variable {T : Type} {o : T → ℕ} {S R : Finset T} {i : T}
variable {V : Type} [Fintype V] {C D : T → ℝ → Op V} {X : Op V}

open Choi Fold

variable [Fintype T]

def assemble [DecidableEq T] (o : T → ℕ) (C : T → ℝ → Op V) (w : T → ℝ) :=
  ∑ S : Finset T, (∏ i ∈ S, w i) • mixedTerm o C C S

theorem center_assemble (o : T → ℕ) (A : Op V) (B : T → Op V) (t : ℝ) (w : T → ℝ) :
    center A B o t w = assemble o (moving A B t) ((t^2) • w) := by
  rw [center,← Equiv.sum_comp (bitEquiv T),assemble]
  refine sum_congr rfl fun S _ => ?_
  change switches (markedBits S) _ • sliceGram _ _ _ _ (markedBits S) = _
  rw [bit_switch,sliceGram,strip_order,Pi.smul_apply,transpose_smul,smul_mul_assoc,
    mul_smul_comm,smul_smul (t^S.card) (t^S.card),← sq,← pow_mul,mul_comm S.card,pow_mul,smul_smul]
  simp only [mixedTerm,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const]
  rw [mul_comm (∏ i ∈ S, w i)]

theorem slab_assemble (o : V → ℕ) (A : Op V) {a : ℝ} (ha : 0 < a) (f : V → ℝ) :
    slabCenter o A a f = assemble (ordering (Label V)) (moving (-A) (leg o) (a/2))
      ((1/4:ℝ) • strengths f) := by
  rw [slabCenter,center_assemble]
  congr 1
  funext i
  simp only [strengths,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

end Polymer

end Kondo
