module

public import Kondo.Geometry

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {m : ℕ}

def reverseDir : Axis × Bool ≃ Axis × Bool where
  toFun d := (d.1, !d.2)
  invFun d := (d.1, !d.2)
  left_inv := by simp [Function.LeftInverse]
  right_inv := by simp [Function.RightInverse, Function.LeftInverse]

theorem back (x : Cube m) (d : Axis × Bool) :
    step (step x d) (reverseDir d) = x := by
  have : delta (m := m) (reverseDir d) = -delta d := by
    ext k
    cases h : d.2 <;> by_cases hk : k = d.1 <;>
      simp [delta, reverseDir, h, hk]
  rw [step, step, this, add_neg_cancel_right]

theorem sign_flip (x : Period m) (s : Bool) :
    stagger (x + if s then 1 else -1) = -stagger x := by
  have h (y : ZMod 2) (b : Bool) : y + (if b then 1 else -1) = 0 ↔ y ≠ 0 := by
    revert y b; decide
  have he (t : Period m) : stagger t =
      if ZMod.castHom (show 2 ∣ 4*m+6 by omega) (ZMod 2) t = 0 then 1 else -1 := by
    have hc : ZMod.castHom (show 2 ∣ 4*m+6 by omega) (ZMod 2) t = (t.val : ZMod 2) := by
      rw [← map_natCast (ZMod.castHom (show 2 ∣ 4*m+6 by omega) (ZMod 2)), ZMod.natCast_zmod_val]
    simp only [stagger, hc, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  rw [he, he, map_add, apply_ite (ZMod.castHom (show 2 ∣ 4*m+6 by omega) (ZMod 2)), map_neg, map_one]
  simp only [h, ite_not]
  split <;> norm_num

theorem phase2 (x : Period m) : stagger x * stagger x = 1 := by
  unfold stagger
  split <;> norm_num

theorem gauge_sq (x : Cube m) (a : Axis) : gauge x a * gauge x a = 1 := by
  unfold gauge
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro b _
  split <;> simp [phase2]

theorem coord_flip (x : Cube m) (d : Axis × Bool) :
    stagger (step x d d.1) = -stagger (x d.1) := by
  simp [step, delta, sign_flip]

theorem coord_off (x : Cube m) (d : Axis × Bool) {a : Axis} (h : a ≠ d.1) :
    step x d a = x a := by
  simp [step, delta, h]

theorem gauge_step (x : Cube m) (d : Axis × Bool) (a : Axis) :
    gauge (step x d) a = if d.1 < a then -gauge x a else gauge x a := by
  let t (y : Cube m) (b : Axis) : ℝ := if b < a then stagger (y b) else 1
  have hs : (∏ b ∈ univ.erase d.1, t (step x d) b) =
      ∏ b ∈ univ.erase d.1, t x b := by
    apply prod_congr rfl
    intro b hb
    simp only [t, coord_off x d (mem_erase.mp hb).1]
  have p (y : Cube m) : gauge y a = t y d.1 * ∏ b ∈ univ.erase d.1, t y b :=
    (mul_prod_erase univ _ (mem_univ d.1)).symm
  rw [p, p x, hs]
  unfold t
  split <;> simp [coord_flip]

theorem cube_bipartite (x : Cube m) (d : Axis × Bool) :
    cubeColor (step x d) = -cubeColor x := by
  unfold cubeColor
  rw [← mul_prod_erase univ _ (mem_univ d.1), coord_flip,
    ← mul_prod_erase univ (fun b => stagger (x b)) (mem_univ d.1), neg_mul]
  congr 2
  apply prod_congr rfl
  intro b hb
  rw [coord_off x d (mem_erase.mp hb).1]

theorem cube_no_loop (x : Cube m) (d : Axis × Bool) : step x d ≠ x := by
  have : Fact (1 < 4*m+6) := ⟨by omega⟩
  intro h
  have he := congrFun h d.1
  cases hh : d.2 <;> simp [step, delta, hh, Period] at he

theorem cube_inj (x : Cube m) : Function.Injective (step x) := by
  have : Fact (1 < 4*m+6) := ⟨by omega⟩
  have hm : (1 : Period m) ≠ -1 := by
    intro h
    have he : (2 : ZMod (4*m+6)) = 0 := by
      rw [show (2 : Period m) = 1 + 1 by norm_num]
      exact eq_neg_iff_add_eq_zero.mp h
    have hh := congrArg ZMod.val he
    rw [show (2 : ZMod (4*m+6)) = ((2 : ℕ) : ZMod (4*m+6)) by norm_num,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hh
    contradiction
  rintro ⟨a,s⟩ ⟨b,t⟩ h
  have he := congrFun (add_left_cancel h) a
  by_cases e : a = b
  · subst b
    cases s <;> cases t <;> simp [delta, hm, Ne.symm hm] at he ⊢
  · cases s <;> simp [delta, e, Period] at he

theorem cube_symm (x y : Cube m) : cubeJ m x y = cubeJ m y x := by
  apply bonds_symm _ _ reverseDir
  · intro i j a
    constructor
    · rintro rfl; exact back _ _
    · rintro rfl
      simpa [reverseDir] using back j (reverseDir a)
  · intro i a
    change gauge (step i a) a.1 = gauge i a.1
    simp [gauge_step]

theorem cube_zero (x : Cube m) : cubeJ m x x = 0 := bonds_zero _ _ x (cube_no_loop x)

theorem cube_sq (x : Cube m) : (∑ j, (cubeJ m x j)^2) = 6 := by
  have h (d : Axis × Bool) : gauge x d.1 ^ 2 = 1 := by rw [sq, gauge_sq]
  simpa [cubeJ, Axis] using bonds_sq step (fun y d => gauge y d.1) x (cube_inj x) h

theorem edgeSign (x : Cube m) (d : Axis × Bool) :
    cubeJ m x (step x d) = gauge x d.1 := bonds_at _ _ x (cube_inj x) d

/-- Product of the physical hopping coefficients around each oriented elementary face. -/
theorem plaquette (x : Cube m) (a b : Axis × Bool) (h : a.1 ≠ b.1) :
    cubeJ m x (step x a) * cubeJ m (step x a) (step (step x a) b) *
    cubeJ m (step (step x a) b) (step x b) * cubeJ m (step x b) x = -1 := by
  have sw : step (step x a) b = step (step x b) a := add_right_comm _ _ _
  rw [cube_symm _ (step x b), cube_symm (step x b) x, edgeSign, edgeSign, edgeSign, sw,
    edgeSign, gauge_step, gauge_step]
  rcases lt_or_gt_of_ne h with ha | ha
  · simp only [ha, not_lt.mpr ha.le, ↓reduceIte]
    linear_combination -gauge x b.1 ^ 2 * gauge_sq x a.1 - gauge_sq x b.1
  · simp only [ha, not_lt.mpr ha.le, ↓reduceIte]
    linear_combination -gauge x b.1 ^ 2 * gauge_sq x a.1 - gauge_sq x b.1

end Kondo
