module

public import Kondo.CoilOrbit
public import Kondo.RevSeries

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


theorem invert (f : Grid N → ℂ) (i j : ZMod N) :
    four (ft f) i j = f (i,j) := by
  have hn : (Fintype.card (Grid N):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [four,div_eq_iff hn]
  simp only [chi,ft,Finset.mul_sum]
  rw [sum_comm]
  have he (k : Grid N) : ∑ x, conj (Bloch.phase x (i,j)) * (f k*Bloch.phase x k) =
      f k * (if k=(i,j) then (Fintype.card (Grid N):ℂ) else 0) := by
    rw [← phase_pair,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [he,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]

theorem four_cap (i j : ZMod N) (f : Grid N → ℂ) (g : Grid N → ℝ)
    (h : ∀ k, ‖f k‖ ≤ g k) : ‖four f i j‖ ≤ DOS.avg g := by
  rw [four,norm_div,Complex.norm_natCast,DOS.avg]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)) (by positivity)
  rw [norm_mul,chi_unit,one_mul]
  exact h k

theorem transform (i j : ZMod N) (f : ℕ → Grid N → ℂ) (g : Grid N → ℂ)
    (m : ℕ) (s : ℝ) :
    four g i j - ∑ n ∈ range m, four (f n) i j * w n s =
      four (fun k => g k - ∑ n ∈ range m, f n k * w n s) i j := by
  simp only [four,div_mul_eq_mul_div,← Finset.sum_div,← sub_div,mul_sub,Finset.sum_sub_distrib,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [sum_comm (s := range m)]

theorem geom_error (hs : 0 < s) (f : Grid N → ℂ)
    (hf : ∀ k, ‖f k‖*s ≤ den s (honeyF k)) (m : ℕ) (i j : ZMod N) :
    ‖four (fun k => f k / (den s (honeyF k):ℂ)) i j -
      ∑ n ∈ range m, four (fun k => f k * (rev k:ℂ)^n) i j * w n s‖ ≤ mom N m/s := by
  rw [transform i j (fun n k => f k*(rev k:ℂ)^n)]
  have he : mom N m/s = DOS.avg (fun k : Grid N => rev k^m/s) := by
    rw [mom,DOS.avg,DOS.avg,← Finset.sum_div,div_right_comm]
  rw [he]
  apply four_cap
  intro k
  have hh := geom hs k m
  have hm : f k / (den s (honeyF k):ℂ) -
      ∑ n ∈ range m, f k * (rev k:ℂ)^n * w n s =
      f k * ↑(rev k^m * base s^m / den s (honeyF k)) := by
    rw [den,show rev k^m*base s^m/(s^2+‖honeyF k‖^2) = _ from eq_sub_of_add_eq' hh]
    push_cast
    simp only [mul_sub,Finset.mul_sum,mul_assoc,div_eq_mul_inv]
  rw [hm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (by have := (rev_bounds k).1; have := base_pos s; unfold den; positivity)]
  have hd := den_pos hs (honeyF k)
  rw [← mul_div_assoc,div_le_div_iff₀ hd hs]
  have hr := pow_nonneg (rev_bounds k).1 m
  have hu := mul_le_of_le_one_right hr (pow_le_one₀ (base_pos s).le (base_max s) (n := m))
  calc
    _ = (rev k^m*base s^m)*(‖f k‖*s) := by ring
    _ ≤ _ := mul_le_mul hu (hf k) (by positivity) hr

end Coil

end Kondo
