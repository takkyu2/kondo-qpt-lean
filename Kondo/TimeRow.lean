module

public import Kondo.TimeBit
public import Kondo.TimeOrder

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

section
variable [Fintype T] {I : Type} [Fintype I] [DecidableEq I] (o : T → ℕ)
  (A : Matrix I I ℝ) (B : T → Matrix I I ℝ) (t : ℝ)

theorem bit_row (S : Finset T) :
    row I (markedBits S) * record o A B =
    A * row I (markedBits S) +
      ∑ i ∈ S, lead o S i • (B i * row I (markedBits (S.erase i))) := by
  rw [row_record o A B]
  congr 1
  simp_rw [bit_order]
  rw [← sum_filter]
  have hf : univ.filter (fun i => markedBits S i = true) = S := by ext; simp [markedBits]
  rw [hf]
  exact sum_congr rfl fun i hi => by rw [mark_flip hi]

theorem strip_deriv (S : Finset T) (s : ℝ) :
    HasDerivAt (strip o A B t (markedBits S))
      ((-t) • ∑ i ∈ S, lead o S i •
      (moving A B t i s * strip o A B t (markedBits (S.erase i)) s)) s := by
  have h := moving_deriv (bit_row o A B S)
    (B := port I (down T) * exp ((-t) • A)) t s
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_assoc (B _),turn_slice A (B _)] at h
  exact h

omit [Fintype T] in
theorem moving_cont (i : T) : Continuous (moving A B t i) := by
  unfold moving
  fun_prop

end

variable [Fintype T] (o : T → ℕ) (A : Op V) (B : T → Op V) (t : ℝ)

theorem strip_order (S : Finset T) :
    strip o A B t (markedBits S) =
      (t ^ S.card) • ordered o (moving A B t) S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hh (x : ℝ) := (ordered_deriv (moving_cont A B t) o S x).const_smul (t^S.card)
    apply end_unique (strip_deriv o A B t S) hh
    · intro x
      rw [neg_smul,smul_neg,neg_inj,flux,Finset.smul_sum,Finset.smul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [ih _ (erase_ssubset hi),Pi.smul_apply,mul_smul_comm,← card_erase_add_one hi,pow_succ]
      simp only [smul_smul]
      congr 1
      ring
    · rw [Pi.smul_apply,ordered_end]
      split
      · rename_i he
        subst S
        have hu : markedBits (∅ : Finset T) = down T := by ext; simp [markedBits,down]
        simp [hu,strip_vac]
      · rename_i he
        have hh : markedBits S ≠ down T := by
          obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
          intro he
          have hd := congrFun he i
          simp [markedBits,hi,down] at hd
        rw [strip_final _ _ _ _ _ hh,smul_zero]

end Polymer

end Kondo
