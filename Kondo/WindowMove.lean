module

public import Kondo.WindowConv

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Window

open Kondo.Cubic DOS Real Routes CWalk
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ} {u w f : Cube m → ℝ}

theorem moved (h : Size m d) (σ : Equiv.Perm Axis) (i : Cube m) :
    Routes.P m d (move σ i) = Routes.P m d i := by
  have he : move σ i = 0 ↔ i=0 := (move σ).injective.eq_iff' (move_zero σ)
  simp only [Routes.P,removed,kernel_perm h.pos,he]

theorem co_move (σ : Equiv.Perm Axis) (i j : Cube m) :
    co (move σ i) (move σ j) = co i j := by
  unfold co char
  rw [← Equiv.prod_comp σ]
  simp only [move_at]

theorem p_move (h : Size m d) (σ : Equiv.Perm Axis) (k : Cube m) :
    p d (move σ k) = p d k := by
  unfold p hat
  rw [← Equiv.sum_comp (move σ)]
  simp only [moved h,co_move]

theorem power_move (h : Size m d) (σ : Equiv.Perm Axis) (n : ℕ) (i : Cube m) :
    power d n (move σ i) = power d n i := by
  unfold power coeff τ
  rw [← Equiv.sum_comp (move σ)]
  simp only [co_move,p_move h]

theorem power_delta (h : Size m d) (n : ℕ) (a : Axis) (b : Bool) :
    power d n (delta (a,b) : Cube m) = power d n (delta (0,true) : Cube m) := by
  have he : move (Equiv.swap 0 a) (delta (0,true) : Cube m) = delta (a,true) := by
    ext i
    obtain ⟨i,rfl⟩ := (Equiv.swap 0 a).surjective i
    rw [move_at]
    have hi : Equiv.swap 0 a i = a ↔ i=0 := by
      constructor
      · exact fun h => (Equiv.swap 0 a).injective (h.trans (Equiv.swap_apply_left _ _).symm)
      · rintro rfl
        exact Equiv.swap_apply_left _ _
    simp [delta,Pi.single_apply,hi]
  rw [← power_move h (Equiv.swap 0 a) n (delta (0,true)),he]
  cases b
  · have hd : (delta (a,false) : Cube m) = -delta (a,true) := by
      ext i
      by_cases hi : i=a <;> simp [delta,hi]
    rw [hd]
    exact coeff_sym _ _
  rfl

theorem power_near (h : Size m d) (n : ℕ) (a : Axis × Bool) :
    power d n (delta a : Cube m) ≤ M m d (n+1)/0.8068 := by
  have he := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (edge h i) (power_nonneg h n i))
  simp only [mul_assoc,← Finset.mul_sum,near_sum,← M_conv,power_delta h,sum_const,card_univ,
    Fintype.card_prod,Fintype.card_bool,Axis,Fintype.card_fin,nsmul_eq_mul] at he
  rw [show a = (a.1,a.2) from rfl,power_delta h,le_div_iff₀ (by norm_num)]
  push_cast at he
  linarith only [he]

end Window

end Kondo
