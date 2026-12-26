module

public import Kondo.RouteMass
public import Kondo.CubicQpos

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

open Routes

variable [NeZero N]

def cosN (k : ZMod N) (i : ℕ) := (root (k * (i:ZMod N))).re

theorem cosN_abs (k : ZMod N) (i : ℕ) : |cosN k i| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (root_norm _)

@[simp] theorem cosN_zero (k : ZMod N) : cosN k 0 = 1 := by simp [cosN]
@[simp] theorem cosN_one (k : ZMod N) : cosN k 1 = (root k).re := by simp [cosN]

theorem root_pair (k : ZMod N) (i : ℕ) :
    ∑ t ∈ ({(i:ℤ),-(i:ℤ)} : Finset ℤ), root (k * (t:ZMod N)) =
      ((mult i * cosN k i : ℝ) : ℂ) := by
  by_cases h : i=0
  · simp [h,mult]
  rw [Finset.sum_insert (by simp; omega),sum_singleton,Int.cast_neg,Int.cast_natCast,
    mul_neg,root_neg,Complex.add_conj]
  simp [mult,h,cosN]

def shape (k : Axis → ZMod N) (p : Point) :=
  cosN (k 0) p.1 * cosN (k 1) p.2.1 * cosN (k 2) p.2.2

def tone (k : Axis → ZMod N) (u : Z) : ℂ := ∏ a, root (k a * (u a : ZMod N))

theorem box_tone (k : Axis → ZMod N) (p : Point) :
    ∑ u ∈ box p, tone k u = ((faces p * shape k p : ℝ) : ℂ) := by
  rw [Routes.box]
  unfold tone
  rw [← Finset.prod_univ_sum (fun a => {key p a,-key p a})
    (fun a (j : ℤ) => root (k a * (j:ZMod N))),Fin.prod_univ_three]
  rw [show key p 0 = p.1 from rfl,show key p 1 = p.2.1 from rfl,
    show key p 2 = p.2.2 from rfl,root_pair,root_pair,root_pair,shape,faces]
  push_cast
  ring

end Grid

end Kondo
