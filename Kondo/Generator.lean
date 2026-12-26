module

public import Kondo.KTGap

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

/-- On-site generators fixing the vacuum and the two excited multiplets. -/
structure Generator (X : Atom) : Prop where
  even : EvenLocal X
  left : X * singlet = 0
  right : singlet * X = 0

theorem Generator.transpose {X : Atom} (h : Generator X) : Generator Xᵀ := by
  refine ⟨?_,?_,?_⟩
  · simpa [EvenLocal,Graded] using (even_graded h.even).transpose
  · simpa using congrArg Matrix.transpose h.right
  · simpa using congrArg Matrix.transpose h.left

theorem Generator.part_comm {X : Atom} (h : Generator X) (a : Tag) :
    X * part a = part a * X := by
  have ht := h.even
  unfold EvenLocal at ht
  rw [parityQ, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm] at ht
  have hh : X * (charge*charge) = charge*charge*X :=
    smul_right_injective _ (show (2:ℝ) ≠ 0 by norm_num) (sub_left_inj.mp ht).symm
  fin_cases a <;> simp [part, h.left, h.right, hh, mul_sub, sub_mul]

variable {V : Type} [Fintype V] {o : V → ℕ} {I : Pattern V} {A : Op V} {X : Atom}

theorem Generator.site_comm (h : Generator X) (i j : V) (a : Tag) :
    partAt j a * atSite i X = atSite i X * partAt j a := by
  by_cases he : j = i
  · subst j; rw [partAt, ← lift_mul, ← lift_mul, h.part_comm]
  exact disjoint_sites he _ _

theorem Generator.site_kill (h : Generator X) (i : V) :
    atSite i X * block 0 = 0 := by
  have hh : atSite i X * P i = 0 := by rw [P, ← lift_mul,h.left,lift_zero]
  conv_lhs => rhs; rw [← show P i * block 0 = block 0 by simp]
  rw [← mul_assoc,hh,zero_mul]

theorem Pure.gen_comm (ho : Function.Injective o) (ha : Pure o I A)
    (h : Generator X) (i : V) : Pure o I (Kondo.comm (atSite i X) A) := by
  by_cases hi : I i = 0
  · rw [Kondo.comm,ha.off hi h.even,sub_self]
    exact Pure.zero _ _
  have hz : A * atSite i X = 0 := by
    rw [← ha.leg hi,mul_assoc,P,← lift_mul,h.right,lift_zero,mul_zero]
  rw [Kondo.comm,hz,sub_zero]
  refine ⟨by rw [mul_assoc,ha.src],?_,?_⟩
  · intro j hj
    rw [← mul_assoc,h.site_comm,mul_assoc,ha.dst j hj]
  · intro j hj p Y hy
    have hg := Inside.site (S := active I) ho h.even ((active_mem _ _).mpr hi)
    rw [mul_assoc,ha.away j hj p Y hy,mul_smul_comm,← mul_assoc,
      hg j (by simp [hj]) p Y hy,mul_assoc]

theorem piece_generator (ho : Function.Injective o) (h : Generator X)
    (hc : Commute (total V X) A) (I : Pattern V) :
    Commute (piece o I A) (total V X) := by
  have hp : Pure o I (comm (total V X) (piece o I A)) := by
    rw [total, comm_sum]
    exact Pure.sum _ _ fun i _ => (piece_pure o ho I A).gen_comm ho h i
  have hI : total V X * block I = block I * total V X := by
    rw [total, Finset.sum_mul, Finset.mul_sum]
    exact sum_congr rfl fun i _ => tensor_comm _ (h.part_comm (I i))
  have hz : total V X * block 0 = 0 := by
    rw [total, Finset.sum_mul]
    exact sum_eq_zero fun i _ => h.site_kill i
  apply Commute.symm
  apply comm_eq.mp
  apply Pure.unique ho hp (Pure.zero o I)
  rw [Kondo.comm,sub_mul,mul_assoc,piece_column,mul_assoc _ (total V X),hz,mul_zero,
    ← mul_assoc,← mul_assoc,hI,mul_assoc (block I) _ A,hc.eq,mul_assoc,mul_assoc,hz,
    mul_zero,mul_zero,sub_zero,zero_mul]

end Kondo
