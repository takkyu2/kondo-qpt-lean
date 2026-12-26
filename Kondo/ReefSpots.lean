module

public import Kondo.AxisOrbit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reef

open Real DOS Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


open Reverse Axis
variable {L : ℕ} {d : ℝ}

abbrev Spot := ℕ × ℤ × ℤ

def three (w : ℕ) (i j : ℤ) : List Spot := [(w,i,i),(w,i,j),(w,j,i)]
def six (w : ℕ) (i j k : ℤ) : List Spot :=
  [(w,i,j),(w,j,i),(w,i,k),(w,k,i),(w,j,k),(w,k,j)]

def sameSide := six 114 1 0 (-1) ++ three 53 (-1) 2 ++ three 53 1 (-2)
def across := three 1450 0 1 ++ three 529 1 (-1) ++ six 30 2 0 (-1) ++
  six 90 2 1 (-2) ++ three 46 (-1) 3

theorem mem_three {a b : ℤ} {w : ℕ} {s : Spot} :
    s ∈ three w a b ↔ s.1 = w ∧ Tri a b s.2.1 s.2.2 := by
  simp only [three,List.mem_cons,List.not_mem_nil,Prod.ext_iff,Tri]
  tauto

theorem mem_six {a b c : ℤ} {w : ℕ} {s : Spot} :
    s ∈ six w a b c ↔ s.1 = w ∧ Hex a b c s.2.1 s.2.2 := by
  simp only [six,List.mem_cons,List.not_mem_nil,Prod.ext_iff,Hex]
  tauto

abbrev small (v : ℤ × ℤ) := v.1.natAbs ≤ 3 ∧ v.2.natAbs ≤ 3

theorem same_data :
    (sameSide.map Prod.snd).Nodup ∧ (∀ x ∈ sameSide, small x.2) := by decide +kernel

theorem across_data :
    (across.map Prod.snd).Nodup ∧ (∀ x ∈ across, small x.2) := by decide +kernel

def site (N : ℕ) (s : Spot) : Torus N := (s.2.1,s.2.2)
def volume (l : List Spot) : ℝ := (l.map fun s => (s.1:ℝ)).sum

theorem volumes : volume sameSide = 6*114+6*53 ∧
    volume across = 3*(1450+529+2*30+2*90+46) := by
  norm_num [volume,sameSide,across,three,six]

end Reef

end Kondo
