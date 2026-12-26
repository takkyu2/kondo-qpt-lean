module

public import Kondo.Synthesize

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {I J : Pattern V} {A B D : Op V}

def overlay (I J : Pattern V) : Pattern V := fun i => if I i = 0 then J i else I i

omit [Fintype V] in
@[simp] theorem overlay_zero (I : Pattern V) : overlay I 0 = I := by
  funext i; by_cases h : I i = 0 <;> simp [overlay,h]

omit [Fintype V] in
@[simp] theorem zero_overlay (I : Pattern V) : overlay 0 I = I := by funext i; simp [overlay]

theorem disj_iff : Disjoint (active I) (active J) ↔ ∀ i, I i = 0 ∨ J i = 0 := by
  simp [Finset.disjoint_left, imp_iff_not_or]

theorem Pure.on_block (ha : Pure o I A) (h : block J * B = B) :
    block (overlay I J) * (A * B) = A * B := by
  apply recover_block
  intro i
  by_cases he : I i = 0
  · have hf : partAt i (J i) * B = B := by
      conv_lhs => rw [← h]
      rw [← mul_assoc, partAt_block]
      simp [h]
    have hc : A * partAt i (J i) = partAt i (J i) * A := by
      simpa [partAt] using ha.away i he _ _ (even_graded (part_even (J i)))
    simp only [overlay, he, ↓reduceIte, ← mul_assoc, ← hc]
    rw [mul_assoc,hf]
  · simp only [overlay, he, ↓reduceIte, ← mul_assoc, ha.dst i he]

theorem Pure.on_vac (ha : Pure o I A) :
    block I * (A * block 0) = A * block 0 := by
  simpa using ha.on_block (block_sq 0)

theorem Pure.sub (ha : Pure o I A) (hb : Pure o I B) : Pure o I (A-B) := by
  simpa [sub_eq_add_neg] using ha.add (hb.smul (-1))

theorem Pure.unique (ho : Function.Injective o) (ha : Pure o I A) (hb : Pure o I B)
    (he : A * block 0 = B * block 0) : A = B := by
  have hh : (A-B)*block 0 = 0 * (block (0:Pattern V)) := by rw [sub_mul,he,sub_self,zero_mul]
  exact sub_eq_zero.mp (((ha.sub hb).iff_col_zero ho).mp ((vnorm_eq hh).trans vnorm_zero))

theorem Pure.rebuild (ho : Function.Injective o) (ha : Pure o I A) :
    piece o I A = A := by
  apply Pure.unique ho (piece_pure o ho _ _) ha
  rw [piece_column,mul_assoc,ha.on_vac]

theorem Pure.comm (ho : Function.Injective o) (ha : Pure o I A) (hb : Exterior o ∅ B) :
    A * B = B * A := by
  simpa only [← show piece o I A = create o (block I * A) by rfl, ha.rebuild ho] using
    hb.create_comm (block I * A)

theorem Pure.separate_norm (ho : Function.Injective o) (ha : Pure o I A)
    (h : block J * B = B) (hd : Disjoint (active I) (active J)) :
    vacNorm (A * B) = vacNorm A * vacNorm B := by
  have he := emptyAt_push (active I) J (fun i hi =>
    (disj_iff.mp hd i).resolve_left ((active_mem i I).mp hi))
  rw [ha.norm_mul ho]
  conv_lhs => rhs; arg 1; rhs; rw [← h]
  rw [← mul_assoc, he, h]

theorem Pure.norm_le (ho : Function.Injective o) (ha : Pure o I A)
    (h : block J * B = B) : vacNorm (A * B) ≤ vacNorm A * vacNorm B := by
  by_cases hd : Disjoint (active I) (active J)
  · exact (ha.separate_norm ho h hd).le
  rw [disj_iff] at hd
  push Not at hd
  obtain ⟨i,hi,hj⟩ := hd
  conv_lhs => rw [← h]
  rw [← mul_assoc, ha.miss hi hj, zero_mul, vnorm_zero]
  exact mul_nonneg (vnorm_nn _) (vnorm_nn _)

theorem Pure.disjoint_product (ho : Function.Injective o) (ha : Pure o I A) (hb : Pure o J B)
    (h : Disjoint (active I) (active J)) :
    vacNorm (A * B) = vacNorm A * vacNorm B := by
  have he := ha.separate_norm ho hb.on_vac h
  rw [← mul_assoc,
    show vacNorm (A * B * block 0) = vacNorm (A * B) from vnorm_eq (by rw [mul_assoc, block_sq]),
    show vacNorm (B * block 0) = vacNorm B from vnorm_eq (by rw [mul_assoc, block_sq])] at he
  exact he

end Kondo
