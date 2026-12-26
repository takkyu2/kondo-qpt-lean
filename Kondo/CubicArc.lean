module

public import Kondo.CubicRadial

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Cubic

open DOS Real
open scoped ComplexConjugate

variable {m n N : ℕ} {d s x y g T : ℝ} {K : Cube m → Cube m → ℝ}
  {w f v : Cube m → ℝ}

theorem arc_eq (i : Period m) : arc i = 0 ↔ i = 0 := by
  have he : arc i = 0 ↔ nearZero i = 0 :=
    ⟨fun h => ZMod.val_injective _ (h.trans ZMod.val_zero.symm),
      fun h => by rw [arc,h,ZMod.val_zero]⟩
  rw [he,nearZero]
  split <;> simp

theorem radius_pos {k : Cube m} (hk : k ≠ 0) : 1 ≤ radius k := by
  by_contra! hh
  have he : arc (k 0) = 0 ∧ arc (k 1) = 0 ∧ arc (k 2) = 0 := by
    unfold radius at hh
    omega
  simp only [arc_eq] at he
  exact hk (by funext i; fin_cases i; exact he.1; exact he.2.1; exact he.2.2)

theorem gap_arc (k : Cube m) :
    (4*(radius k:ℝ))^2 ≤ ((4*m+6:ℕ):ℝ)^2 * Q k := by
  have h : ∃ i, radius k = arc (k i) := by
    unfold radius
    rcases max_choice (arc (k 0)) (max (arc (k 1)) (arc (k 2))) with h|h
    · exact ⟨0,h⟩
    rcases max_choice (arc (k 1)) (arc (k 2)) with h'|h'
    · exact ⟨1,h.trans h'⟩
    exact ⟨2,h.trans h'⟩
  obtain ⟨i,hi⟩ := h
  rw [hi,qaxis]
  refine (pow_le_pow_left₀ (by positivity) (chord (k i)) 2).trans ?_
  rw [mul_pow,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    root_norm,map_one (conj : ℂ →+* ℂ),mul_one,Complex.normSq_one]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  apply le_trans _ (single_le_sum (f := fun j => 2*(1-(root (k j)).re))
    (fun j _ => qaxis_nn _) (mem_univ i))
  exact le_of_eq (by ring)

end Cubic

end Kondo
