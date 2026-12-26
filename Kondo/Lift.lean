module

public import Kondo.Model

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {i j : V}

theorem op_ext {A B : Op V} (h : ∀ v : Config V → ℝ, A *ᵥ v = B *ᵥ v) :
    A = B := by
  exact Matrix.ext_iff_mulVec.mpr h

theorem act (i : V) (A : Atom) (v : Config V → ℝ) (x : Config V) :
    (atSite i A *ᵥ v) x = ∑ b : Orb, A (x i) b * v (Function.update x i b) := by
  change (∑ y, atSite i A x y * v y) = _
  let f : Orb → Config V := Function.update x i
  have hf : Function.Injective f := by
    intro a b h
    simpa [f] using congrFun h i
  calc
    _ = ∑ y ∈ univ.image f, atSite i A x y * v y := by
      symm
      apply sum_subset (subset_univ _)
      intro y _ hy
      have hn : Function.update x i (y i) ≠ y := fun he =>
        hy (mem_image.mpr ⟨y i, mem_univ _, he⟩)
      simp [atSite, hn]
    _ = _ := by
      rw [sum_image hf.injOn]
      simp [atSite, f]

@[simp] theorem lift_zero (i : V) : atSite i 0 = 0 := by
  ext x y
  simp [atSite]

@[simp] theorem lift_one (i : V) : atSite i 1 = 1 := by
  apply op_ext
  intro v
  ext x
  simp [act, Matrix.one_apply]

theorem lift_add (i : V) (A B : Atom) :
    atSite i (A + B) = atSite i A + atSite i B := by
  ext x y
  simp [atSite]
  split <;> simp

theorem lift_sub (i : V) (A B : Atom) :
    atSite i (A - B) = atSite i A - atSite i B := by
  ext x y
  simp [atSite]
  split <;> simp

theorem lift_smul (i : V) (t : ℝ) (A : Atom) :
    atSite i (t • A) = t • atSite i A := by
  ext x y
  simp [atSite]

theorem lift_mul (i : V) (A B : Atom) :
    atSite i (A * B) = atSite i A * atSite i B := by
  apply op_ext
  intro v
  ext x
  simp only [← mulVec_mulVec, act, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    Function.update_self, Function.update_idem, mul_assoc]
  rw [sum_comm]

omit [Fintype V] in
theorem update_rev (i : V) (x y : Config V) :
    Function.update x i (y i) = y ↔ Function.update y i (x i) = x := by
  constructor <;> intro h
  · rw [← h]
    simp
  · rw [← h]
    simp

@[simp] theorem lift_transpose (i : V) (A : Atom) :
    (atSite i A)ᵀ = atSite i Aᵀ := by
  ext x y
  simp only [atSite, transpose_apply, of_apply]
  simp only [update_rev i y x]

theorem disjoint_sites (h : i ≠ j) (A B : Atom) :
    atSite i A * atSite j B = atSite j B * atSite i A := by
  apply op_ext
  intro v
  ext x
  simp only [← mulVec_mulVec, act, Finset.mul_sum, Function.update_of_ne h,
    Function.update_of_ne h.symm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [Function.update_comm h, mul_left_comm]

theorem diagonal_action (d : Config V → ℝ) (v : Config V → ℝ) (x : Config V) :
    (diagonal d *ᵥ v) x = d x * v x := by
  simp [Matrix.mulVec, dotProduct, diagonal_apply]

/-- A pointwise sign condition transports through any local matrix. -/
theorem diagonal_move (i : V) (d : Config V → ℝ) (A : Atom) (s : ℝ)
    (h : ∀ (x : Config V) (b : Orb),
      d x * A (x i) b = s * (A (x i) b * d (Function.update x i b))) :
    diagonal d * atSite i A = s • (atSite i A * diagonal d) := by
  apply op_ext
  intro v
  ext x
  simp only [← mulVec_mulVec, smul_mulVec, Pi.smul_apply, smul_eq_mul, diagonal_action,
    act, Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [← mul_assoc, h]

end Kondo
