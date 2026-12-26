module

public import Kondo.WindowResidue
public import Kondo.WindowAlgebra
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

theorem moment2 (h : Size m d) : M m d 2 ≤ 0.1125 := by
  have he := mono (fun k : Cube m => poly2 (Grid.profile_abs k) (r_one h k))
  simp only [← decompose,add,mul,const] at he
  unfold M
  linarith only [he,Grid.moment2 h.box,cross h]

theorem moment3 (h : Size m d) : M m d 3 ≤ 0.0067 := by
  have he := mono (fun k : Cube m => poly3 (Grid.profile_abs k) (r_one h k))
  simp only [← decompose,add,mul,const] at he
  unfold M
  linarith only [he,Grid.moment3 h.box,Grid.moment2 h.box]

theorem moment4 (h : Size m d) : M m d 4 ≤ 0.0365 := by
  have he := mono (fun k : Cube m => poly4 (Grid.profile_abs k) (r_one h k))
  simp only [← decompose,add,mul,const] at he
  unfold M
  linarith only [he,Grid.moment4 h.box,Grid.moment2 h.box]

theorem moment5 (h : Size m d) : M m d 5 ≤ 0.0059 := by
  have he := mono (fun k : Cube m => poly5 (Grid.profile_abs k) (r_one h k))
  simp only [← decompose,add,mul,const] at he
  unfold M
  linarith only [he,Grid.moment5 h.box,Grid.moment4 h.box]

theorem even (d : ℝ) (n : ℕ) (x : Cube m) :
    power d (2*n) x ≤ M m d (2*n) := by
  refine mono fun k => ?_
  exact mul_le_of_le_one_right (by dsimp only; rw [pow_mul]; positivity) (le_of_abs_le (co_abs k x))

theorem third (h : Size m d) (x : Cube m) : power d 3 x ≤ 0.0642 := by
  have he := mono (fun k : Cube m => mid (co_abs k x) (p d k))
  simp only [add,mul] at he
  have h2 := moment2 h
  have h4 := moment4 h
  unfold M at h2 h4
  unfold power coeff
  linarith only [he,h2,h4]

end Window

end Kondo
