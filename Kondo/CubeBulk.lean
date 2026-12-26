module

public import Kondo.Geometry
public import Kondo.ThermR

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

def freeBox (g u T h : ℝ) (c : Bool) (m : ℕ) :=
  let B := H (ordering _) (cubeJ m) g u - h • M cubeColor
  (-T)*Real.log (partitionQ B T c)/(Fintype.card (Cube m):ℝ)

def freeBulk (g u T h : ℝ) := Filter.limUnder Filter.atTop (freeBox g u T h true)
def cubeMagnetization (g u T : ℝ) := Filter.limUnder (nhdsWithin (0:ℝ) (Set.Ioi 0))
  (fun h => (freeBulk g u T 0-freeBulk g u T h)/h)

end Kondo
