module

public import Kondo.Modes

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

theorem site_formula (o : V → ℕ) (η : V → ℝ) (A : Atom) (v : Config V → ℝ)
    (s a b : Bits V) (i : V) :
    wave o η (atSite i A *ᵥ v) s a b = phase o η s a b *
      ∑ w, A (basis (s i) (a i) (b i)) w * v (Function.update (unpack s a b) i w) := by
  rw [wave_entry,act]
  rfl

theorem wave_z (o : V → ℕ) (η : V → ℝ) (v : Config V → ℝ) (s a b : Bits V) (i : V) :
    wave o η (atSite i locZ *ᵥ v) s a b = zval (s i) * wave o η v s a b := by
  rw [site_formula,bits_z _ _ _ (fun w => v (Function.update (unpack s a b) i w)),
    unpack_at]
  simp [wave_entry,mul_left_comm]

theorem wave_q (o : V → ℕ) (η : V → ℝ) (v : Config V → ℝ) (s a b : Bits V) (i : V) :
    wave o η (atSite i charge *ᵥ v) s a b = (num (a i)-num (b i)) * wave o η v s a b := by
  rw [site_formula,bits_q _ _ _ (fun w => v (Function.update (unpack s a b) i w)),
    unpack_at]
  simp [wave_entry,mul_left_comm]

theorem wave_el (o : V → ℕ) (η : V → ℝ) (v : Config V → ℝ) (s a b : Bits V) (i : V) :
    wave o η (atSite i elZ *ᵥ v) s a b =
      ((num (a i)+num (b i)-1)/2)*wave o η v s a b := by
  rw [site_formula,bits_el _ _ _ (fun w => v (Function.update (unpack s a b) i w)),
    unpack_at]
  simp [wave_entry,mul_left_comm]

theorem car_formula (o : V → ℕ) (η : V → ℝ) (t : Bool) (v : Config V → ℝ)
    (s a b : Bits V) (i : V) :
    wave o η (c o i t *ᵥ v) s a b = lead o i (unpack s a b) *
      wave o η (atSite i (lower t) *ᵥ v) s a b := by
  rw [c,← mulVec_mulVec,wave_entry,wave_entry,jw,diagonal_action]
  exact mul_left_comm _ _ _

variable (hp : ∀ i, η i * η i = 1)
include hp

theorem wave_raise (o : V → ℕ) (i : V) (v : Config V → ℝ) (s : Bits V) :
    wave o η (atSite i raiseS *ᵥ v) s =
      if s i then (-η i) • wave o η v (flip i s) else 0 := by
  ext a b
  rw [site_formula,flip_up _ _ _ (fun w => v (Function.update (unpack s a b) i w))]
  split
  · rw [unpack_at,Function.update_eq_self,Function.update_eq_self,source hp o v,
      ← mul_assoc,phase_spin hp]
    rfl
  · simp

theorem wave_lower (o : V → ℕ) (i : V) (v : Config V → ℝ) (s : Bits V) :
    wave o η (atSite i raiseSᵀ *ᵥ v) s =
      if s i then 0 else (-η i) • wave o η v (flip i s) := by
  ext a b
  rw [site_formula,flip_down _ _ _ (fun w => v (Function.update (unpack s a b) i w))]
  split
  · simp
  rw [unpack_at,Function.update_eq_self,Function.update_eq_self,source hp o v,
    ← mul_assoc,phase_spin hp]
  rfl

theorem wave_up (ho : Function.Injective o) (i : V) (v : Config V → ℝ) (s : Bits V) :
    wave o η (c o i false *ᵥ v) s = stripe V * (mode o i false * wave o η v s) := by
  ext a b
  rw [car_formula,site_formula,ann_up _ _ _ (fun w => v (Function.update (unpack s a b) i w)),
    stripe,Matrix.diagonal_mul,mode_mul]
  by_cases h : a i = true
  · simp [h]
  rw [ite_eq_right h,unpack_at,Function.update_eq_self,Function.update_eq_self,
    source hp o v,← mul_assoc (phase _ _ _ _ _),phase_up hp,← mul_assoc (lead _ _ _),
    ← mul_assoc,lead_sq,one_mul,split_sign ho]
  have ha : a i = false := Bool.eq_false_iff.mpr h
  unfold flip
  rw [ha,show sig false = 1 by simp [sig],mul_one,ite_eq_left rfl]
  rw [mul_comm (before o i a),mul_assoc,← mul_assoc (before o i a),before_sq,one_mul]

theorem wave_down (ho : Function.Injective o) (i : V) (v : Config V → ℝ) (s : Bits V) :
    wave o η (c o i true *ᵥ v) s = η i • (stripe V * (wave o η v s * mode o i false)) := by
  ext a b
  rw [car_formula,site_formula,ann_dn _ _ _ (fun w => v (Function.update (unpack s a b) i w)),
    Matrix.smul_apply,smul_eq_mul,stripe,Matrix.diagonal_mul,mul_mode]
  split
  next h =>
    rw [unpack_at,Function.update_eq_self,Function.update_eq_self,source hp o v,
      mul_left_comm (phase _ _ _ _ _),← mul_assoc (phase _ _ _ _ _),phase_hole hp,
      lead_unpack,split_sign ho i a]
    rw [h,ite_eq_left (show true = !false by rfl)]
    unfold flip
    rw [h]
    linear_combination (before o i a * before o i b * sig (a i) * η i * after o i a *
      wave o η v s a (Function.update b i (!true))) * offset_sq o i
  next h => simp [Bool.eq_false_iff.mpr h]

end Fold
end Kondo
