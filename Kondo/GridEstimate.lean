module

public import Kondo.GridCode
public import Kondo.GridGiven
public import Kondo.GridFold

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
attribute [local irreducible] atoms table cells

def point (i j l : ℕ) : Freq 16 := ![i,j,l]

def approx3 (i j l : ℕ) (p : Point) :=
  rounded (i*p.1)*rounded (j*p.2.1)*rounded (l*p.2.2)

def scaled (i j l : ℕ) := (code i j l : ℝ)/unit - 1

theorem scaled_eq (i j l : ℕ) :
    scaled i j l = (∑ e ∈ table, val e * approx3 i j l e.1) / 59105652 := by
  have hx (e : Entry) : (item i j l e : ℝ) =
      4 * (10^7)^3 * (val e + val e * approx3 i j l e.1) := by
    rw [item,Nat.cast_mul,Nat.cast_mul,prod3_eq]
    unfold val approx3
    ring
  have hc : code i j l = ∑ e ∈ table, item i j l e := by
    rw [table,List.sum_toFinset _ cells_unique,code]
  simp only [scaled,hc,Nat.cast_sum,hx,← Finset.mul_sum,sum_add_distrib,sum0,unit,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem diff {u v a b r t : ℝ} (hu : |u| ≤ 1) (hb : |b| ≤ 1)
    (h₁ : |u-a| ≤ r) (h₂ : |v-b| ≤ t) : |u*v-a*b| ≤ r+t := by
  rw [show u*v-a*b = (u-a)*b + u*(v-b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hb).trans h₁)
    ((mul_le_of_le_one_left (abs_nonneg _) hu).trans h₂)

theorem estimate3 (i j l : ℕ) (p : Point) :
    |approx3 i j l p - shape (point i j l) p| ≤ 3/10^7 := by
  let f := diff (rounded_abs (i*p.1)) (cosN_abs (j : ZMod 16) p.2.1)
    (approx i p.1) (approx j p.2.1)
  have hu : |rounded (i*p.1) * rounded (j*p.2.1)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (rounded_abs _)).trans (rounded_abs _)
  exact (diff hu (cosN_abs _ _) f (approx l p.2.2)).trans (by norm_num)

end Grid

end Kondo
