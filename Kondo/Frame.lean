module

public import Kondo.Duo

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I : Pattern V}
  {A B : Op V} {Y Z : Atom} {η : V → ℝ}


variable {D : Type} [Fintype D] [DecidableEq D]

structure Frame (D : Type) [DecidableEq D] where
  e : D → D → Atom
  mult : ∀ a b c d, e a b * e c d = if b = c then e a d else 0
  trans : ∀ a b, (e a b)ᵀ = e b a

namespace Frame

def support (F : Frame D) := ∑ a, F.e a a
def cap (F G : Frame D) (i j : V) := ∑ a, ∑ b, duo i j (F.e a b) (G.e a b)

variable (F G : Frame D)

theorem cap_trans (h : i ≠ j) : (F.cap G i j)ᵀ = F.cap G i j := by
  simp only [cap,transpose_sum,duo_trans h,trans]
  exact sum_comm

theorem cap_entry (h : i ≠ j) (a b c d : D) :
    F.cap G i j * duo i j (F.e a b) (G.e c d) =
      if a = c then ∑ x, duo i j (F.e x b) (G.e x d) else 0 := by
  rw [cap,Finset.sum_mul]
  have he (x : D) : (∑ y, duo i j (F.e x y) (G.e x y)) *
      duo i j (F.e a b) (G.e c d) =
      if a = c then duo i j (F.e x b) (G.e x d) else 0 := by
    rw [Finset.sum_mul,sum_eq_single a]
    · rw [duo_mul h,mult,mult,ite_eq_left rfl]
      split <;> simp_all
    · intro y _ hy
      rw [duo_mul h,mult,ite_eq_right hy,duo_zero]
    · simp
  simp only [he]
  split <;> simp_all

theorem cap_square (h : i ≠ j) :
    F.cap G i j * F.cap G i j = (Fintype.card D : ℝ) • F.cap G i j := by
  conv_lhs => rhs; rw [cap]
  simp only [Finset.mul_sum,cap_entry F G h,↓reduceIte,sum_const,card_univ]
  rw [Nat.cast_smul_eq_nsmul,cap]
  exact congrArg (fun X : Op V => Fintype.card D • X) sum_comm

theorem cap_site (h : i ≠ j) (a b : D) :
    F.cap G i j * atSite i (F.e a b) =
      ∑ x, duo i j (F.e x b) (G.e x a) := by
  rw [cap,Finset.sum_mul]
  apply sum_congr rfl
  intro x _
  rw [Finset.sum_mul,sum_eq_single a]
  · rw [duo_left h,mult,ite_eq_left rfl]
  · intro y _ hy
    rw [duo_left h,mult,ite_eq_right hy,duo_zero]
  · simp

theorem cap_right (h : i ≠ j) (a b c d : D) :
    duo i j (F.e a b) (G.e c d) * F.cap G i j =
      if b = d then ∑ x, duo i j (F.e a x) (G.e c x) else 0 := by
  have he := congrArg Matrix.transpose (F.cap_entry G h b a d c)
  simpa only [transpose_mul,cap_trans F G h,duo_trans h,trans,
    apply_ite Matrix.transpose,transpose_sum,transpose_zero] using he

theorem cap_slice (h : i ≠ j) (a b : D) :
    F.cap G i j * atSite i (F.e a b) * F.cap G i j =
      if a = b then F.cap G i j else 0 := by
  rw [cap_site F G h,Finset.sum_mul]
  by_cases he : a = b
  · subst b
    simp only [cap_right F G h,↓reduceIte]
    rfl
  simp only [cap_right F G h,Ne.symm he,he,↓reduceIte,sum_const_zero]

theorem cap_away (hi : i ≠ k) (hj : j ≠ k) (X : Atom) :
    F.cap G i j * atSite k X = atSite k X * F.cap G i j := by
  simp only [cap,Finset.sum_mul,Finset.mul_sum,duo_away hi hj]

theorem cap_overlap (h : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    F.cap G i j * F.cap G i k * F.cap G i j = F.cap G i j * atSite k G.support := by
  have he (a b : D) :
      F.cap G i j * duo i k (F.e a b) (G.e a b) * F.cap G i j =
      if a = b then F.cap G i j * atSite k (G.e a b) else 0 := by
    rw [duo,← mul_assoc,mul_assoc _ (atSite k _),← cap_away F G hi hj,
      ← mul_assoc,cap_slice F G h]
    split <;> simp
  conv_lhs => lhs; rhs; rw [cap]
  simp only [Finset.mul_sum,Finset.sum_mul,he,support,lift_sum]
  simp

end Frame

end Kondo
