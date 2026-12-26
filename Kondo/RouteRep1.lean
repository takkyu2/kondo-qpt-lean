module

public import Kondo.RouteSeed1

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

def c1000 := seed1
theorem r1000 : Rep 1 c1000 0 0 0 := seed_rep1

def c1100 := single 1 c1000
theorem r1100 : Rep 1 c1100 1 0 0 := r1000.one

def c1200 := stretch c1000 c1100 1
theorem r1200 : Rep 1 c1200 2 0 0 := Rep.up (i := 1) r1000 r1100

def c1110 := pair 1 c1000 c1100 c1200
theorem r1110 : Rep 1 c1110 1 1 0 := r1000.two r1100 r1200

def c1210 := stretch c1100 c1110 1
theorem r1210 : Rep 1 c1210 2 1 0 := Rep.up (i := 1) r1100.first r1110

def c1111 := triple 1 c1100 c1110 c1210
theorem r1111 : Rep 1 c1111 1 1 1 := r1100.three r1110 r1210

def c1211 := stretch c1110 c1111 1
theorem r1211 : Rep 1 c1211 2 1 1 := Rep.up (i := 1) r1110.last.first r1111

def c1220 := stretch c1200 c1210 1
theorem r1220 : Rep 1 c1220 2 2 0 := Rep.up (i := 1) r1200.first r1210.first

def c1221 := stretch c1210 c1211 1
theorem r1221 : Rep 1 c1221 2 2 1 := Rep.up (i := 1) r1210.last.first r1211.first

def c1222 := stretch c1220 c1221 1
theorem r1222 : Rep 1 c1222 2 2 2 := Rep.up (i := 1) r1220.last.first r1221.last.first

def c1300 := stretch c1100 c1200 2
theorem r1300 : Rep 1 c1300 3 0 0 := Rep.up (i := 2) r1100 r1200

def c1310 := stretch c1110 c1210 2
theorem r1310 : Rep 1 c1310 3 1 0 := Rep.up (i := 2) r1110 r1210

def c1311 := stretch c1111 c1211 2
theorem r1311 : Rep 1 c1311 3 1 1 := Rep.up (i := 2) r1111 r1211

def c1320 := stretch c1210 c1220 2
theorem r1320 : Rep 1 c1320 3 2 0 := Rep.up (i := 2) r1210.first r1220

def c1321 := stretch c1211 c1221 2
theorem r1321 : Rep 1 c1321 3 2 1 := Rep.up (i := 2) r1211.first r1221

def c1322 := stretch c1221 c1222 2
theorem r1322 : Rep 1 c1322 3 2 2 := Rep.up (i := 2) r1221.last.first r1222

def c1330 := stretch c1310 c1320 2
theorem r1330 : Rep 1 c1330 3 3 0 := Rep.up (i := 2) r1310.first r1320.first

def c1400 := stretch c1200 c1300 3
theorem r1400 : Rep 1 c1400 4 0 0 := Rep.up (i := 3) r1200 r1300

def c1410 := stretch c1210 c1310 3
theorem r1410 : Rep 1 c1410 4 1 0 := Rep.up (i := 3) r1210 r1310

def c1411 := stretch c1211 c1311 3
theorem r1411 : Rep 1 c1411 4 1 1 := Rep.up (i := 3) r1211 r1311

end Routes

end Kondo
