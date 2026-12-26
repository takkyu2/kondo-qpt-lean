module

public import Kondo.Dictionary

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

def flip (i : V) (a : Bits V) := Function.update a i (!(a i))

omit [Fintype V] in
@[simp] theorem flip_here (i : V) (a : Bits V) : flip i a i = !(a i) :=
  Function.update_self _ _ _

omit [Fintype V] in
@[simp] theorem flip_there (h : i ≠ j) (a : Bits V) : flip j a i = a i :=
  Function.update_of_ne h _ _

omit [Fintype V] in
@[simp] theorem flip_twice (i : V) (a : Bits V) : flip i (flip i a) = a := by
  simp [flip]

omit [Fintype V] in
theorem flip_commute (h : i ≠ j) (a : Bits V) :
    flip i (flip j a) = flip j (flip i a) := by
  funext k
  by_cases hi : k = i
  · simp [hi,h]
  by_cases hj : k = j
  · simp [hj,Ne.symm h]
  simp [hi,hj]

def mode (o : V → ℕ) (i : V) (t : Bool) : Mat V :=
  .of fun a b => if a i = t then if flip i a = b then before o i a else 0 else 0

theorem mode_mul (o : V → ℕ) (i : V) (t : Bool) (X : Mat V) (a b : Bits V) :
    (mode o i t * X) a b = if a i = t then before o i a * X (flip i a) b else 0 := by
  by_cases h : a i = t <;> simp [Matrix.mul_apply,mode,h]

theorem mode_trans (o : V → ℕ) (i : V) (t : Bool) :
    (mode o i t)ᵀ = mode o i (!t) := by
  ext a b
  by_cases h : flip i a = b
  · subst b
    have he : before o i (flip i a) = before o i a := before_same _ _ _ _
    simp [mode,he]
  have hn : flip i b ≠ a := fun e => h (by rw [← e,flip_twice])
  simp [mode,hn,h]

theorem mul_mode (o : V → ℕ) (i : V) (t : Bool) (X : Mat V) (a b : Bits V) :
    (X * mode o i t) a b = if b i = !t then before o i b * X a (flip i b) else 0 := by
  change (X * mode o i t)ᵀ b a = _
  rw [transpose_mul,mode_trans,mode_mul,transpose_apply]

theorem before_flip (o : V → ℕ) (i j : V) (a : Bits V) :
    before o j (flip i a) = (if o i < o j then -1 else 1) * before o j a := by
  rw [← before_change o i j a,mul_right_comm,before_sq,one_mul]
  rfl

def occ (i : V) : Mat V := diagonal fun a => num (a i)
def stripe (V : Type) [Fintype V] : Mat V := diagonal sProd

theorem stripe_sq (V : Type) [Fintype V] : stripe V * stripe V = 1 := by
  rw [stripe,diagonal_mul_diagonal]
  simp_rw [sProd_sq]
  exact diagonal_one

@[simp] theorem stripe_trans (V : Type) [Fintype V] : (stripe V)ᵀ = stripe V := by simp [stripe]
@[simp] theorem occ_trans (i : V) : (occ i)ᵀ = occ i := by simp [occ]

theorem mode_occ (o : V → ℕ) (i : V) :
    mode o i true * mode o i false = occ i := by
  ext a b
  rw [mode_mul,occ,Matrix.diagonal_apply]
  simp only [mode,of_apply,flip_twice,flip_here,before_flip,lt_self_iff_false,↓reduceIte]
  cases a i <;> by_cases k : a = b <;> simp [k,num,before_sq]

theorem mode_vac (o : V → ℕ) (i : V) :
    mode o i false * mode o i true = 1 - occ i := by
  ext a b
  rw [mode_mul,Matrix.sub_apply,occ,Matrix.diagonal_apply,Matrix.one_apply]
  simp only [mode,of_apply,flip_twice,flip_here,before_flip,lt_self_iff_false,↓reduceIte]
  cases a i <;> by_cases k : a = b <;> simp [k,num,before_sq]

theorem mode_opp (ho : Function.Injective o) (h : i ≠ j) (p q : Bool) :
    mode o i p * mode o j q = -(mode o j q * mode o i p) := by
  apply (mul_one _).symm.trans
  refine Eq.trans ?_ (mul_one _)
  rw [neg_mul,mul_assoc,mul_assoc]
  ext a b
  simp only [mode_mul,Matrix.neg_apply,flip_there h,flip_there (Ne.symm h),before_flip]
  rw [flip_commute h]
  rcases lt_or_gt_of_ne (ho.ne h) with he|he <;>
    simp only [he,not_lt.mpr he.le,↓reduceIte] <;> split_ifs <;> ring

end Fold
end Kondo
