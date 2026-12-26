module

public import Kondo.CoilIntegral
public import Kondo.CoilInvert

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Coil

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d : ℝ} {u a : ℂ}

variable {b : ℕ → ℝ} {lo hi : ℝ} {i j : ZMod (L+3)} {ε : ℂ}

theorem sq_error (hs : 0 < s) (ha : ‖a‖ ≤ s⁻¹)
    (hu : ‖a-u‖ ≤ mom N m/s) :
    |‖a‖^2-‖u‖^2| ≤ 3*mom N m/s^2 := by
  have hh := (abs_norm_sub_norm_le a u).trans hu
  have ht := hh.trans (div_le_div_of_nonneg_right (mom_le_one N m) hs.le)
  rw [one_div] at ht
  have hv : ‖a‖+‖u‖ ≤ 3/s := by
    rw [div_eq_mul_inv]
    linarith only [ha,(abs_le.mp ht).1]
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ ‖a‖+‖u‖ by positivity)]
  exact (mul_le_mul hv hh (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem trunc (hs : 0 < s) (p q : Bool) (f : Grid (L+3) → ℂ)
    (hf : ∀ k, ‖f k‖*s ≤ den s (honeyF k))
    (hr : ∀ k : Grid (L+3), ft (row p q s) k = f k / (den s (honeyF k):ℂ))
    (hc : ∀ n < m, four (fun k => f k * (rev k:ℂ)^n) i j = ε * b n) :
    |pole (q,i,j) (p,0) s - ‖ε‖^2*approx b m s^2| ≤ 3*mom (L+3) m/s^2 := by
  have hh := geom_error hs f hf m i j
  have he : (∑ n ∈ range m, four (fun k => f k * (rev k:ℂ)^n) i j * w n s) =
      ε * ↑(approx b m s) := by
    rw [approx,Complex.ofReal_sum,Finset.mul_sum]
    exact sum_congr rfl fun n hn => by rw [hc n (mem_range.mp hn),Complex.ofReal_mul,mul_assoc]
  rw [he,← funext hr,invert] at hh
  have hu := sq_error hs (free_point_inv honey_symm hs (p,0) (q,i,j)) hh
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hu
  exact hu

theorem truncA (hs : 0 < s) (p : Bool) (he : ‖ε‖=1)
    (hc : ∀ n < m, A (L+3) n i j = ε * b n) :
    |pole (p,i,j) (p,0) s - s^2*approx b m s^2| ≤ 3*mom (L+3) m/s^2 := by
  let α := -Complex.I*s
  have hf (k : Grid (L+3)) : ‖α‖*s ≤ den s (honeyF k) := by
    simp only [α,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hs,den]
    nlinarith
  have hr (k : Grid (L+3)) : ft (row p p s) k = α / (den s (honeyF k):ℂ) := by
    rw [row_value _ _ k hs,ite_eq_left rfl]
    rfl
  have hv (n : ℕ) (hn : n < m) :
      four (fun k : Grid (L+3) => α * (rev k:ℂ)^n) i j = α*ε*b n := by
    rw [mul_assoc,← hc n hn]
    simp only [A,even,four,radial,symb,Complex.ofReal_pow,← mul_div_assoc,Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  have ht := trunc hs p p (fun _ => α) hf hr hv
  simpa only [α,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hs,he,mul_one] using ht

theorem truncB (hs : 0 < s) (he : ‖ε‖=1)
    (hc : ∀ n < m, B (L+3) n i j = ε * b n) :
    |pole (false,i,j) (true,0) s - 1*approx b m s^2| ≤ 3*mom (L+3) m/s^2 := by
  have hf (k : Grid (L+3)) : ‖honeyF k‖*s ≤ den s (honeyF k) := by
    unfold den
    nlinarith [sq_nonneg (s-‖honeyF k‖)]
  have hr (k : Grid (L+3)) : ft (row true false s) k = honeyF k / (den s (honeyF k):ℂ) := by
    simp [row_value _ _ k hs,off]
  have hv (n : ℕ) (hn : n < m) :
      four (fun k : Grid (L+3) => honeyF k * (rev k:ℂ)^n) i j = ε*b n := by
    simpa only [B,odd,radial,symb,Complex.ofReal_pow] using hc n hn
  have ht := trunc hs true false honeyF hf hr hv
  simpa only [he,one_pow] using ht

end Coil

end Kondo
