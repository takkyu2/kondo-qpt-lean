module

public import Kondo.GridUniform
public import Kondo.GridBound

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

open Reverse

def money (t : ℕ) :=
  let den := 19999997*unit-10^7*t
  if den=0 then 80500000 else 10^13*unit/den+1

def cost (n t : ℕ) :=
  if t ≥ unit then unit^n+(t-unit)^n
  else if n%2=0 then unit^n+(unit-t)^n else unit^n-(unit-t)^n

def copies (i : ℕ) : ℕ := if i=0 ∨ i=8 then 1 else 2

def weighted (f : ℕ → ℕ) (i j l : ℕ) :=
  copies i * copies j * copies l * f (code i j l)

def row (i : ℕ) (f : ℕ → ℕ) :=
  let w := weighted f
  w i i i + 3*addUp (fun j => w i i j + w i j j + 2*addUp (w i j) j) i

end Grid

end Kondo
