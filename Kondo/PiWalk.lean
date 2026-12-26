module

public import Kondo.WalkFour

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Set
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Conduct

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {s z d b : ℝ}
  {f : V → D → V} {A B : Matrix V V ℂ}

variable {m : ℕ}

def straight (x : Cube m) (d : Six) := step (step x d) d

def travel (x : Cube m) (u : Cube m → ℂ) (d e : Six) :=
  (gauge x d.1 : ℂ) * ((gauge (step x d) e.1 : ℂ) * u (step (step x d) e))

theorem same_axis (x : Cube m) (u : Cube m → ℂ) (d e : Six) (he : d.1 = e.1) :
    travel x u d e = u (step (step x d) e) := by
  have hh : (gauge x e.1 : ℂ)*(gauge x e.1 : ℂ) = 1 := by exact_mod_cast gauge_sq x e.1
  rw [travel,gauge_step,he,ite_eq_right (lt_irrefl _),← mul_assoc,hh,one_mul]

theorem turn_cancel (x : Cube m) (u : Cube m → ℂ) (d e : Six) :
    travel x u d e + travel x u e d =
      2 * (if d.1 = e.1 then u (step (step x d) e) else 0) := by
  have ht : step (step x d) e = step (step x e) d := add_right_comm _ _ _
  by_cases he : d.1 = e.1
  · rw [same_axis x u d e he,same_axis x u e d he.symm,ht,ite_eq_left he,two_mul]
  rw [travel,travel,ht,gauge_step,gauge_step,ite_eq_right he]
  rcases lt_or_gt_of_ne he with h|h <;>
    simp only [h,not_lt.mpr h.le,↓reduceIte,Complex.ofReal_neg] <;> ring

theorem turn_sum (x : Cube m) (u : Cube m → ℂ) (d : Six) :
    (∑ e : Six, if d.1 = e.1 then u (step (step x d) e) else 0) = u x + u (straight x d) := by
  rw [Fintype.sum_prod_type]
  have hb := back x d
  rcases d with ⟨a,s⟩
  cases s <;> simp [reverseDir] at hb <;> simp [sum_add_distrib,hb,straight,add_comm]

theorem square_action (x : Cube m) (u : Cube m → ℂ) :
    (hopping (cubeJ m) *ᵥ (hopping (cubeJ m) *ᵥ u)) x =
      (↑(6:ℝ) : ℂ)*u x + ∑ d, u (straight x d) := by
  have hv : (hopping (cubeJ m) *ᵥ (hopping (cubeJ m) *ᵥ u)) x =
      ∑ d, ∑ e, travel x u d e := by
    simp only [cubeJ,DOS.bonds_action,Finset.mul_sum,travel]
  rw [hv]
  have hh := sum_congr (rfl : (univ : Finset Six) = _) fun d _ =>
    sum_congr (rfl : (univ : Finset Six) = _) fun e _ => turn_cancel x u d e
  simp only [sum_add_distrib,← Finset.mul_sum,turn_sum,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hh
  rw [sum_comm (f := travel x u)] at hh
  rw [sum_comm (f := travel x u)]
  push_cast at *
  linear_combination hh/2

end Conduct

end Kondo
