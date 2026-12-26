module

public import Kondo.RevKernel
public import Kondo.RevOnSite
public import Kondo.RevSquareInt

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

open DOS
variable {N : ℕ} [NeZero N]

open MeasureTheory Set Levels
variable {f h : ℝ → ℝ} {s d C B : ℝ}

variable {L : ℕ}

theorem q_partial (x : Honey L) (m : ℕ) (hs : 0 < s) :
    poly (L+3) m s ≤ qSq (honeyJ L) x s ∧
    qSq (honeyJ L) x s ≤ poly (L+3) m s + mom (L+3) m/s^2 := by
  rw [(DOS.honey_modes x).q honey_symm hs]
  exact ⟨partial_le hs _,partial_ge hs _⟩

theorem support (x : Honey L) (hs : 0 < s) : s^2*qSq (honeyJ L) x s ≤ 1 := by
  have hh := free_col honey_symm hs x
  rw [← one_div,le_div_iff₀ (by positivity),mul_comm] at hh
  exact hh

theorem sq_gap {a b c k : ℝ} (_ha : 0 ≤ a) (hb : a ≤ b) (hk : 0 ≤ k)
    (ht : k*b ≤ 1) (hc : b ≤ a+c) :
    k*b^2 ≤ k*a^2 + 2*c := by
  have hd := sub_nonneg.mpr hb
  have hu := mul_le_mul_of_nonneg_left hb hk
  have he := mul_le_mul_of_nonneg_right (add_le_add (hu.trans ht) ht) hd
  linarith only [he,hc]

theorem onsite_poly (x : Honey L) (m : ℕ) (hs : 0 < s) :
    series (mom (L+3)) raise m s ≤ pole x x s ∧
    pole x x s ≤ series (mom (L+3)) raise (2*m) s + 2*mom (L+3) m/s^2 := by
  rw [pole,onsite_eq x hs]
  obtain ⟨hl,hu⟩ := even_poly (L+3) m s
  obtain ⟨h1,h2⟩ := q_partial x m hs
  refine ⟨hl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (partial_nn _ _ _) h1 _)
    (sq_nonneg _)),?_⟩
  rw [mul_div_assoc]
  exact (sq_gap (partial_nn _ _ _) h1 (sq_nonneg s) (support x hs) h2).trans
    (add_le_add_left hu _)

end Reverse

end Kondo
