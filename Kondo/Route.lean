module

public import Kondo.Faithful

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

variable {e : ℝ} {X Y P N : Panels V} {s a b : Bits V}

theorem before_ne (o : V → ℕ) (i : V) (a : Bits V) : before o i a ≠ 0 :=
  left_ne_zero_of_mul_eq_one (before_sq o i a)

theorem leg_match (o : V → ℕ) (hl : b i = true) (hr : a i = false) (k l : V)
    (hn : (mode o k true * mode o l false) b a ≠ 0) : k = i := by
  by_contra he
  rw [mode_mul] at hn
  by_cases ht : b k = true
  · rw [ite_eq_left ht] at hn
    have hv := right_ne_zero_of_mul hn
    simp only [mode,of_apply] at hv
    split at hv
    next h =>
      split at hv
      next h₂ =>
        by_cases hk : l = i
        · subst l
          rw [flip_there (Ne.symm he),hl] at h
          contradiction
        have hh := congrFun h₂ i
        simp [Ne.symm he,Ne.symm hk,hl,hr] at hh
      contradiction
    contradiction
  simp [ht] at hn

theorem hop_match (o : V → ℕ) (hi : b i = true) (hi' : a i = false)
    (hj : b j = false) (hj' : a j = true) (k l : V)
    (hn : (mode o k true * mode o l false) b a ≠ 0) : k=i ∧ l=j := by
  refine ⟨leg_match o hi hi' k l hn,leg_match o hj' hj l k ?_⟩
  change (mode o k true * mode o l false)ᵀ a b ≠ 0 at hn
  rw [transpose_mul,mode_trans,mode_trans,Bool.not_false,Bool.not_true] at hn
  exact hn

theorem hop_active (o : V → ℕ) (hi : a i = false) (hj : a j = true) :
    (mode o i true * mode o j false) (flip i (flip j a)) a ≠ 0 := by
  have hh : i ≠ j := by rintro rfl; rw [hi] at hj; contradiction
  rw [mode_mul,flip_here,flip_there hh,hi,Bool.not_false,ite_eq_left rfl,flip_twice]
  apply mul_ne_zero (before_ne _ _ _)
  simp [mode,hj,before_ne]

theorem side_active (o : V → ℕ) (g u : ℝ) (s : Bits V) (hi : a i = false)
    (hj : a j = true) (he : J i j ≠ 0) :
    side o J g u s (flip i (flip j a)) a ≠ 0 := by
  let b := flip i (flip j a)
  have hh : i ≠ j := by rintro rfl; rw [hi] at hj; contradiction
  have hl : b i = true := by simp [b,hh,hi]
  have hr : b j = false := by simp [b,Ne.symm hh,hj]
  have hne : b ≠ a := fun e => by rw [e,hi] at hl; contradiction
  have hc (k l : V) (h : k ≠ i ∨ l ≠ j) :
      (J k l • (mode o k true * mode o l false)) b a = 0 := by
    rw [Matrix.smul_apply,smul_eq_mul]
    suffices hm : (mode o k true * mode o l false) b a = 0 by rw [hm,mul_zero]
    by_contra hn
    obtain ⟨p,q⟩ := hop_match o hl hi hr hj k l hn
    exact h.elim (· p) (· q)
  have hd (k : V) : shift g u k s b a = 0 := by simp [shift,hne]
  change side o J g u s b a ≠ 0
  simp only [side,colorHop,Matrix.add_apply,Matrix.neg_apply,Matrix.sum_apply,hd,
    sum_const_zero,add_zero,neg_ne_zero]
  rw [sum_eq_single i]
  · rw [sum_eq_single j]
    · rw [Matrix.smul_apply,smul_eq_mul]
      exact mul_ne_zero he (hop_active o hi hj)
    · exact fun k _ hk => hc i k (.inr hk)
    · simp
  · exact fun k _ hk => sum_eq_zero (fun l _ => hc k l (.inl hk))
  · simp

def shuffle (i j : V) (a : Bits V) : Bits V := a ∘ Equiv.swap i j

omit [Fintype V] in
theorem change_symm (i j : V) (a : Bits V) : shuffle i j a = shuffle j i a := by
  rw [shuffle,Equiv.swap_comm]; rfl

omit [Fintype V] in
theorem change_of_ne (hi : a i = false) (hj : a j = true) :
    shuffle i j a = flip i (flip j a) := by
  have hh : i ≠ j := by rintro rfl; rw [hi] at hj; contradiction
  funext k
  by_cases h : k = i
  · simp [shuffle,h,hi,hj,hh]
  by_cases h' : k = j
  · simp [shuffle,h',hi,hj,Ne.symm hh]
  simp [shuffle,h,h',Equiv.swap_apply_of_ne_of_ne h h']

omit [Fintype V] in
theorem shuffle_unchanged (h : a i = a j) : shuffle i j a = a := by
  funext k
  by_cases hi : k = i
  · simp [hi,shuffle,h]
  by_cases hj : k = j
  · simp [hj,shuffle,h]
  simp [shuffle,Equiv.swap_apply_of_ne_of_ne hi hj]

omit [Fintype V] in
theorem shuffle_involution (i j : V) (a : Bits V) :
    shuffle i j (shuffle i j a) = a := by funext k; simp [shuffle]

omit [Fintype V] in
theorem shuffle_three {k : V} (hi : k ≠ i) (hj : k ≠ j) (a : Bits V) :
    shuffle i j (shuffle j k (shuffle i j a)) = shuffle i k a := by
  funext r
  by_cases hr : r = i
  · simp [shuffle,hr,Equiv.swap_apply_of_ne_of_ne hi hj]
  by_cases hk : r = k
  · simp [shuffle,hk,Equiv.swap_apply_of_ne_of_ne hi hj]
  by_cases hj' : r = j
  · subst r
    by_cases h : j = i
    · subst j; simp [shuffle]
    simp [shuffle,Equiv.swap_apply_of_ne_of_ne h (Ne.symm hj),
      Equiv.swap_apply_of_ne_of_ne (Ne.symm h) (Ne.symm hi)]
  simp [shuffle,Equiv.swap_apply_of_ne_of_ne hr hj',Equiv.swap_apply_of_ne_of_ne hr hk,
    Equiv.swap_apply_of_ne_of_ne hj' hk]

def Reach {V : Type} (J : V → V → ℝ) (i j : V) :=
  Relation.ReflTransGen (fun a b => J a b ≠ 0) i j

namespace Cone

variable (F : Floor o J η g u e) (C : Cone o J g u e X)
include F C

theorem edge_swap (he : J i j ≠ 0) (hx : Dead X s a) : Dead X s (shuffle i j a) := by
  by_cases hh : a i = a j
  · rwa [shuffle_unchanged hh]
  cases hi : a i <;> cases hj : a j
  · exact False.elim (hh (hi.trans hj.symm))
  · rw [change_of_ne hi hj]
    exact C.along F hx (side_active _ _ _ _ hi hj he)
  · rw [change_symm,change_of_ne hj hi]
    exact C.along F hx (side_active _ _ _ _ hj hi (by rw [F.symm j i]; exact he))
  · exact False.elim (hh (hi.trans hj.symm))

theorem path_swap (he : Reach J i j) (hx : Dead X s a) : Dead X s (shuffle i j a) := by
  induction he generalizing a with
  | refl => rwa [shuffle_unchanged rfl]
  | @tail j k _ he ih =>
    by_cases hi : k = i
    · subst k; rwa [shuffle_unchanged rfl]
    by_cases hj : k = j
    · subst k; exact ih hx
    rw [← shuffle_three hi hj]
    exact ih (C.edge_swap F he (ih hx))

theorem swap_spin (hd : s i ≠ a i) (hx : Dead X s a) : Dead X (flip i s) (flip i a) := by
  apply C.across F hx
  have he : a i = !(s i) := by cases hs : s i <;> cases ha : a i <;> simp_all
  simp [swapAt,mode,he,before_ne]

end Cone

end Fold
end Kondo
