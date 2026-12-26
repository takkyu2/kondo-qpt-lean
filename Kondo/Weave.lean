module

public import Kondo.Folding

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

def switches (a : Bits V) (f : V → ℝ) : ℝ := ∏ k, if a k then f k else 1

theorem switches_sq (a : Bits V) {f : V → ℝ} (hf : ∀ i, f i * f i = 1) :
    switches a f * switches a f = 1 := by
  rw [switches,← prod_mul_distrib]
  exact prod_eq_one fun _ _ => by split <;> simp [hf]

theorem switches_flip (a : Bits V) {f : V → ℝ} (hf : ∀ i, f i * f i = 1) (i : V) :
    switches a f * switches (Function.update a i (!(a i))) f = f i := by
  rw [switches,switches,← prod_mul_distrib,prod_eq_single i]
  · rw [Function.update_self]
    cases a i <;> simp
  · intro k _ hk
    rw [Function.update_of_ne hk]
    split <;> simp [hf]
  · simp

theorem before_same (o : V → ℕ) (i : V) (a : Bits V) (b : Bool) :
    before o i (Function.update a i b) = before o i a := by
  apply prod_congr rfl
  intro j _
  by_cases h : j = i <;> simp [h]

theorem before_change (o : V → ℕ) (i j : V) (a : Bits V) :
    before o j a * before o j (Function.update a i (!(a i))) =
      if o i < o j then -1 else 1 := by
  rw [before,before,← prod_mul_distrib,prod_eq_single i]
  · rw [Function.update_self]
    cases a i <;> split <;> norm_num [sig]
  · intro k _ hk
    rw [Function.update_of_ne hk]
    split <;> simp
  · simp

def strings (o : V → ℕ) (a b : Bits V) : ℝ :=
  switches a fun i => offset o i * before o i a * before o i b

theorem pair_three (a b c d e f : ℝ) :
    a*b*c*(d*e*f) = a*d*(b*e)*(c*f) := by ring

theorem strings_sq (o : V → ℕ) (a b : Bits V) :
    strings o a b * strings o a b = 1 := by
  apply switches_sq
  intro i
  rw [pair_three,offset_sq,before_sq,before_sq,one_mul,one_mul]

theorem through_up (o : V → ℕ) (i : V) (s a b : Bits V) :
    strings o a b * strings o (Function.update a i (!(a i))) b =
      lead o i (unpack s a b) * after o i a := by
  rw [lead_unpack,strings,strings,switches,switches,← prod_mul_distrib]
  let z := offset o i * before o i a * before o i b
  have he : z = ∏ j, if i = j then z else 1 := by simp
  change _ = z * after o i a
  conv => rhs; lhs; rw [he]
  rw [after,← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  by_cases hk : k = i
  · subst k
    rw [Function.update_self,before_same]
    cases a i <;> simp [z]
  rw [Function.update_of_ne hk,ite_eq_right (Ne.symm hk),one_mul]
  cases a k
  · simp [sig]
  simp only [↓reduceIte]
  rw [pair_three,offset_sq,before_change,before_sq]
  simp only [one_mul,mul_one]
  rfl

theorem through_hole (o : V → ℕ) (i : V) (a b : Bits V) :
    strings o a b * strings o a (Function.update b i (!(b i))) = after o i a := by
  rw [strings,strings,switches,switches,← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  cases a k
  · simp [sig]
  simp only [↓reduceIte]
  rw [pair_three,offset_sq,before_change,before_sq]
  simp only [one_mul,mul_one]
  rfl

def phase (o : V → ℕ) (η : V → ℝ) (s a b : Bits V) : ℝ :=
  switches s (fun i => -η i) * switches b (fun i => η i * offset o i) * strings o a b

variable (hp : ∀ i, η i * η i = 1)
include hp

omit [Fintype V] in
theorem inv_neg (i : V) : -η i * -η i = 1 := by simp [hp]

theorem inv_off (o : V → ℕ) (i : V) : η i * offset o i * (η i * offset o i) = 1 := by
  rw [mul_mul_mul_comm,hp,offset_sq,one_mul]

theorem phase_sq (o : V → ℕ) (s a b : Bits V) :
    phase o η s a b * phase o η s a b = 1 := by
  rw [phase,pair_three,switches_sq _ (inv_neg hp),
    switches_sq _ (inv_off hp o),strings_sq,one_mul,one_mul]

theorem phase_spin (o : V → ℕ) (s a b : Bits V) (i : V) :
    phase o η s a b * phase o η (Function.update s i (!(s i))) a b = -η i := by
  rw [phase,phase,pair_three,switches_flip _ (inv_neg hp),
    switches_sq _ (inv_off hp o),strings_sq,mul_one,mul_one]

theorem phase_up (o : V → ℕ) (s a b : Bits V) (i : V) :
    phase o η s a b * phase o η s (Function.update a i (!(a i))) b =
      lead o i (unpack s a b) * after o i a := by
  rw [phase,phase,pair_three,switches_sq _ (inv_neg hp),
    switches_sq _ (inv_off hp o),through_up o i s,one_mul,one_mul]

theorem phase_hole (o : V → ℕ) (s a b : Bits V) (i : V) :
    phase o η s a b * phase o η s a (Function.update b i (!(b i))) =
      η i * offset o i * after o i a := by
  rw [phase,phase,pair_three,switches_sq _ (inv_neg hp),
    switches_flip _ (inv_off hp o),through_hole,one_mul]

end Fold
end Kondo
