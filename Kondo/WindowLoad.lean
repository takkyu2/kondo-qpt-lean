module

public import Kondo.WindowSelect
public import Kondo.WindowSpread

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

variable {ω : Op (Cube m) →ₗ[ℝ] ℝ}

theorem pair_load (h : Size m d) (hf : ∀ k, f k^2 ≤ stepSize*scale (p d k))
    (hs : ∀ i j, 0 ≤ cubeColor i*cubeColor j*zz ω i j) (i j : Cube m) :
    (∑ k, f k^2 / 8 * (freeK (cubeJ m) d i j * (cubeColor i*cubeColor j*zz ω i j) *
      (basis k i*cubeColor i-basis k j*cubeColor j)^2)) ≤
      off m d * stepSize * 2.1 * (Routes.P m d (j-i)*(cubeColor i*cubeColor j*zz ω i j)) := by
  by_cases hij : i=j
  · simp [hij,P_zero]
  have hh := sum_le_sum (s:=univ) (fun k =>
    fun _ => mul_le_mul_of_nonneg_right (hf k)
      (sq_nonneg (basis k i*cubeColor i-basis k j*cubeColor j)))
  simp only [mul_assoc stepSize,← Finset.mul_sum] at hh
  have hp := off_pos h
  have hw := hh.trans (mul_le_mul_of_nonneg_left (spread h i j) step_pos.le)
  have hn := mul_nonneg (kernel_nonneg m h.pos (j-i)) (hs i j)
  have he : off m d * Routes.P m d (j-i) = kernel m d (j-i) := by
    rw [Routes.P,removed,ite_eq_right (sub_ne_zero.mpr (Ne.symm hij)),sub_zero,mul_div_cancel₀ _ hp.ne']
  rw [reduce h.pos]
  have ht := mul_le_mul_of_nonneg_left hw hn
  rw [Finset.mul_sum] at ht
  apply le_trans (b:=kernel m d (j-i)*(cubeColor i*cubeColor j*zz ω i j) *
    (stepSize*16.8)/8)
  · refine le_trans ?_ (div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 8))
    rw [Finset.sum_div]
    exact sum_le_sum fun k _ => le_of_eq (by ring)
  rw [← he]
  exact le_of_eq (by ring)

theorem load_bound (h : Size m d) (hf : ∀ k, f k^2 ≤ stepSize*scale (p d k))
    (hs : ∀ i j, 0 ≤ cubeColor i*cubeColor j*zz ω i j) :
    (∑ k, f k^2/8 * Readout.load (freeK (cubeJ m) d) cubeColor ω (basis k)) ≤
      off m d * stepSize * 2.1 * (∑ k, p d k * magnet ω k) := by
  rw [magnet_sum]
  simp only [Readout.load,Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun j _ => pair_load h hf hs i j
where
  magnet_sum : ∑ k, p d k * magnet ω k =
      ∑ i, ∑ j, Routes.P m d (j-i)*(cubeColor i*cubeColor j*zz ω i j) := by
    simp only [magnet,p,← Interpolate.spectral,Interpolate.form,(P_ok h).1.recover]

end Window

end Kondo
