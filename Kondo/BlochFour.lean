module

public import Kondo.BlochChar

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bloch

open Real DOS Diffusion
open scoped ComplexConjugate

variable {N L : ℕ} [NeZero N] {x y a b z u v : ℂ} {s d g r t : ℝ}

def ft (f : Torus N → ℂ) (k : Torus N) := ∑ p, f p * phase k p

theorem ft_zero (f : Torus N → ℂ) :
    (∑ k, ft f k) = f 0 * Fintype.card (Torus N) := by
  unfold ft
  rw [sum_comm]
  simp only [← Finset.mul_sum,phase_sum,mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]

theorem skew (x y : ℂ) (p q : Torus N) :
    (∑ k, (x * phase k p)*conj (y * phase k q)) =
      if p=q then (x*conj y)*Fintype.card (Torus N) else 0 := by
  simp only [map_mul,mul_mul_mul_comm x _ (conj y),← Finset.mul_sum,phase_pair,mul_ite,mul_zero]

theorem parse (f : Torus N → ℂ) :
    (∑ k, ‖ft f k‖^2) = (∑ p, ‖f p‖^2)*Fintype.card (Torus N) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  simp only [ft,map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [skew,sum_ite_eq',mem_univ,↓reduceIte]

theorem translate (f : Torus N → ℂ) (k x : Torus N) :
    ft (fun y => f (y+x)) k = ft f k * phase k (-x) := by
  rw [ft,ft,← Equiv.sum_comp (Equiv.addRight x) (fun y => f y*phase k y),Finset.sum_mul]
  simp only [Equiv.coe_addRight,mul_assoc,← phase_right,add_neg_cancel_right]

end Bloch

end Kondo
