module

public import Kondo.Route

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

variable {e : ℝ} {X Y P N : Panels V} {s a b : Bits V}

def count (a : Bits V) := ∑ i, (if a i then 1 else 0 : ℕ)

def down (V : Type) : Bits V := fun _ => false
def full (V : Type) : Bits V := fun _ => true

theorem count_cast (a : Bits V) : (count a : ℝ) = ∑ i, num (a i) := by
  simp [count,num]

theorem down_count (V : Type) [Fintype V] : count (down V) = 0 := by simp [count,down]
theorem full_count (V : Type) [Fintype V] : count (full V) = Fintype.card V := by
  simp [count,full]

theorem count_shuffle (a : Bits V) (i j : V) :
    count (shuffle i j a) = count a :=
  Equiv.sum_comp (Equiv.swap i j) (fun k => if a k then 1 else (0:ℕ))

theorem count_flip (a : Bits V) (i : V) :
    count (flip i a) + (if a i then 1 else 0) = count a + (if a i then 0 else 1) := by
  unfold count
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun k => if a k then (1:ℕ) else 0)
    (mem_univ i),flip_here]
  have he : ∑ k ∈ univ.erase i, (if flip i a k then (1:ℕ) else 0) =
      ∑ k ∈ univ.erase i, (if a k then (1:ℕ) else 0) :=
    sum_congr rfl fun k hk => by rw [flip_there (mem_erase.mp hk).1]
  rw [he]
  cases a i <;> simp <;> omega

theorem count_bounds (a : Bits V) : count a ≤ Fintype.card V := by
  rw [← full_count]
  unfold count
  exact sum_le_sum fun i _ => by cases a i <;> simp [full]

theorem count_zero (h : count a = 0) : a = down V := by
  funext i
  have ht := count_flip a i
  cases he : a i <;> simp [down]
  rw [he] at ht
  simp [h] at ht

theorem count_max (h : count a = Fintype.card V) : a = full V := by
  funext i
  have ht := count_flip a i
  have hl := count_bounds (flip i a)
  cases he : a i
  · rw [he] at ht
    simp at ht
    omega
  · rfl

theorem count_pos (h : 0 < count a) : ∃ i, a i = true := by
  by_contra! he
  have hc : a = down V := funext fun i => by simpa [down] using he i
  rw [hc,down_count] at h
  exact lt_irrefl _ h

theorem count_lt (h : count a < Fintype.card V) : ∃ i, a i = false := by
  by_contra! he
  have hc : a = full V := funext fun i => by simpa [full] using he i
  rw [hc,full_count] at h
  exact lt_irrefl _ h

namespace Cone

variable (F : Floor o J η g u e) (C : Cone o J g u e X)
include F C

theorem central (hc : ∀ i j, Reach J i j) (hb : count s + count a = Fintype.card V) :
    Dead X s a ↔ Dead X (down V) (full V) := by
  generalize hn : count s = n
  induction n generalizing s a with
  | zero =>
    have ha : count a = Fintype.card V := by omega
    rw [count_zero hn,count_max ha]
  | succ n ih =>
    obtain ⟨i,hi⟩ := count_pos (show 0 < count s by omega)
    obtain ⟨j,hj⟩ := count_lt (show count a < Fintype.card V by omega)
    let b := shuffle i j a
    have hi' : b i = false := by simp [b,shuffle,hj]
    have hl := count_flip s i
    have hr := count_flip b i
    have hk : count b = count a := count_shuffle _ _ _
    simp only [hi,hi',↓reduceIte,Bool.false_eq_true] at hl hr
    rw [← ih (s := flip i s) (a := flip i b) (by omega) (by omega)]
    constructor
    · intro h
      exact C.swap_spin F (by rw [hi,hi']; decide) (C.path_swap F (hc i j) h)
    intro h
    have ht := C.swap_spin F (i := i) (by simp [hi,hi']) h
    rw [flip_twice,flip_twice] at ht
    have hp := C.path_swap F (hc i j) ht
    rwa [show b = shuffle i j a by rfl,shuffle_involution] at hp

end Cone

end Fold
end Kondo
