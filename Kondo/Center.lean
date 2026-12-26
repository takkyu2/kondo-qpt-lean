module

public import Kondo.Balance
public import Kondo.Zero

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

variable {e : ℝ} {X Y P N : Panels V} {s a b : Bits V}

def central (s a : Bits V) := count s + count a = Fintype.card V
def Mid (o : V → ℕ) (η : V → ℝ) (v : Config V → ℝ) :=
  ∀ s a, ¬central s a → wave o η v s a a = 0

def diagonalSpin (s a : Bits V) : ℤ := (count s : ℤ) + (count a : ℤ) - Fintype.card V

theorem spin_value (s a : Bits V) :
    (diagonalSpin s a : ℝ) = ∑ i, (zval (s i) + (num (a i)+num (a i)-1)/2) := by
  simp only [diagonalSpin,Int.cast_sub,Int.cast_add,Int.cast_natCast,count_cast]
  have hh (i : V) : zval (s i) + (num (a i)+num (a i)-1)/2 = num (s i) + num (a i)-1 := by
    unfold zval; ring
  simp only [hh,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem axial_diag (o : V → ℕ) (η : V → ℝ) (v : Config V → ℝ) (s a : Bits V) :
    wave o η (total V axial *ᵥ v) s a a =
      (diagonalSpin s a : ℝ) * wave o η v s a a := by
  simp only [total,Matrix.sum_mulVec,map_sum,Finset.sum_apply,Matrix.sum_apply,
    axial,lift_add,add_mulVec,map_add,Pi.add_apply,Matrix.add_apply,wave_z,wave_el,
    spin_value,Finset.sum_mul,add_mul]

theorem mid_of_zero (o : V → ℕ) (η : V → ℝ) (hz : total V axial *ᵥ v = 0) :
    Mid o η v := by
  intro s a h
  have he := axial_diag o η v s a
  rw [hz,map_zero] at he
  have hn : diagonalSpin s a ≠ 0 := by unfold central at h; unfold diagonalSpin; omega
  exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast hn)

theorem central_pole (V : Type) [Fintype V] : central (down V) (full V) := by
  rw [central,down_count,full_count,zero_add]

theorem center_total (s : Bits V) : central s (fun i => !(s i)) := by
  unfold central count
  rw [← sum_add_distrib]
  exact (sum_congr rfl fun i _ => show (if s i then 1 else 0 : ℕ) + (if !(s i) then 1 else 0)
    = 1 by cases s i <;> rfl).trans (by simp)

def pole (o : V → ℕ) (η : V → ℝ) (v : Config V → ℝ) :=
  wave o η v (down V) (full V) (full V)

namespace Floor

variable (F : Floor o J η g u e)
include F

theorem diag_nonzero (hv : H o J g u *ᵥ v = e • v) (hne : v ≠ 0) :
    ∃ s a, wave o η v s a a ≠ 0 := by
  by_contra! hh
  exact hne (F.detect hv hh)

theorem centered_unique (hc : ∀ i j, Reach J i j) (hv : H o J g u *ᵥ v = e • v)
    (hm : Mid o η v) (hz : pole o η v = 0) : v = 0 := by
  obtain ⟨P,N,h⟩ := F.split hv
  have hh := h.dead F hz
  apply F.detect hv
  intro s a
  by_cases hs : central s a
  · exact h.col ⟨(h.left.central F hc hs).mpr hh.1,(h.right.central F hc hs).mpr hh.2⟩ a
  exact hm _ _ hs

theorem centered_prop (hc : ∀ i j, Reach J i j) (hv : H o J g u *ᵥ v = e • v)
    (hm : Mid o η v) {w : Config V → ℝ} (hw : H o J g u *ᵥ w = e • w)
    (hn : Mid o η w) (hc' : pole o η v ≠ 0) : ∃ r : ℝ, w = r • v := by
  let r := pole o η w / pole o η v
  refine ⟨r, sub_eq_zero.mp (F.centered_unique hc ?_ ?_ ?_)⟩
  · rw [mulVec_sub,mulVec_smul,hv,hw,smul_comm r,smul_sub]
  · intro s a h
    simp [hn s a h,hm s a h]
  · rw [pole,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hc').symm

end Floor

end Fold
end Kondo
