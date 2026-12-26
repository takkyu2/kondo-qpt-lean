module

public import Kondo.RouteSeed0

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

def c0000 := seed0
theorem r0000 : Rep 0 c0000 0 0 0 := seed_rep0

def c0100 := single 0 c0000
theorem r0100 : Rep 0 c0100 1 0 0 := r0000.one

def c0200 := stretch c0000 c0100 1
theorem r0200 : Rep 0 c0200 2 0 0 := Rep.up (i := 1) r0000 r0100

def c0110 := pair 0 c0000 c0100 c0200
theorem r0110 : Rep 0 c0110 1 1 0 := r0000.two r0100 r0200

def c0210 := stretch c0100 c0110 1
theorem r0210 : Rep 0 c0210 2 1 0 := Rep.up (i := 1) r0100.first r0110

def c0111 := triple 0 c0100 c0110 c0210
theorem r0111 : Rep 0 c0111 1 1 1 := r0100.three r0110 r0210

def c0211 := stretch c0110 c0111 1
theorem r0211 : Rep 0 c0211 2 1 1 := Rep.up (i := 1) r0110.last.first r0111

def c0220 := stretch c0200 c0210 1
theorem r0220 : Rep 0 c0220 2 2 0 := Rep.up (i := 1) r0200.first r0210.first

def c0221 := stretch c0210 c0211 1
theorem r0221 : Rep 0 c0221 2 2 1 := Rep.up (i := 1) r0210.last.first r0211.first

def c0222 := stretch c0220 c0221 1
theorem r0222 : Rep 0 c0222 2 2 2 := Rep.up (i := 1) r0220.last.first r0221.last.first

def c0300 := stretch c0100 c0200 2
theorem r0300 : Rep 0 c0300 3 0 0 := Rep.up (i := 2) r0100 r0200

def c0310 := stretch c0110 c0210 2
theorem r0310 : Rep 0 c0310 3 1 0 := Rep.up (i := 2) r0110 r0210

def c0311 := stretch c0111 c0211 2
theorem r0311 : Rep 0 c0311 3 1 1 := Rep.up (i := 2) r0111 r0211

def c0320 := stretch c0210 c0220 2
theorem r0320 : Rep 0 c0320 3 2 0 := Rep.up (i := 2) r0210.first r0220

def c0321 := stretch c0211 c0221 2
theorem r0321 : Rep 0 c0321 3 2 1 := Rep.up (i := 2) r0211.first r0221

def c0400 := stretch c0200 c0300 3
theorem r0400 : Rep 0 c0400 4 0 0 := Rep.up (i := 3) r0200 r0300

end Routes

end Kondo
