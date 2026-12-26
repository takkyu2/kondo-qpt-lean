module

public import Kondo.AxisBound

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Axis

open Real DOS Reverse Bloch Coil
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d r t : ℝ} {u a z c w : ℂ}


structure Perm (f : ZMod N → ZMod N → ℝ) (a : ZMod N) : Prop where
  swap : ∀ i j, f i j = f j i
  turn : ∀ i j, f i j = f (a-i-j) j

def linkA (L : ℕ) (d : ℝ) (i j : ZMod (L+3)) := freeK (honeyJ L) d (true,0) (true,i,j)
def linkB (L : ℕ) (d : ℝ) (i j : ZMod (L+3)) := freeK (honeyJ L) d (true,0) (false,i,j)

variable {i j x y : ZMod (L+3)}


theorem same (hd : 0 < d) {k l t : Honey L}
    (hv : ∀ s : ℝ, 0 < s → pole l k s = pole t k s) :
    freeK (honeyJ L) d k l = freeK (honeyJ L) d k t := by
  have he := Levels.tails_nonneg (f := fun s => pole l k s - pole t k s) hd
    ((pole_int hd l k).sub (pole_int hd t k)) (fun s hs => (sub_nonneg.mpr (hv s (hd.trans hs)).ge))
  have hf := Levels.tails_nonneg (f := fun s => pole t k s - pole l k s) hd
    ((pole_int hd t k).sub (pole_int hd l k)) (fun s hs => (sub_nonneg.mpr (hv s (hd.trans hs)).le))
  rw [Levels.tails_sub hd (pole_int hd l k) (pole_int hd t k),pole_eq,pole_eq] at he
  rw [Levels.tails_sub hd (pole_int hd t k) (pole_int hd l k),pole_eq,pole_eq] at hf
  linarith

theorem permA (hd : 0 < d) : Perm (linkA L d) 0 := by
  constructor
  · intro i j
    apply same hd
    intro s hs
    rw [poleA hs,poleA hs,partA,partA,even_swap]
  intro i j
  apply same hd
  intro s hs
  rw [poleA hs,poleA hs,partA,partA,even_turn,zero_sub]

theorem permB (hd : 0 < d) : Perm (linkB L d) 1 := by
  constructor
  · intro i j
    apply same hd
    intro s hs
    rw [poleB hs,poleB hs,partB,partB,odd_swap]
  intro i j
  apply same hd
  intro s hs
  rw [poleB hs,poleB hs,partB,partB,odd_turn]

theorem flipA (hd : 0 < d) (i j : ZMod (L+3)) :
    linkA L d (-i) (-j) = linkA L d i j := by
  apply same hd
  intro s hs
  rw [poleA hs,poleA hs,partA,partA,Coil.even_neg]

end Axis

end Kondo
