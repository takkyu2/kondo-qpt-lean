module

public import Kondo.AxisCosts
public import Kondo.AxisLoss
public import Kondo.CoilShell
public import Kondo.RevEdge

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


theorem middleB (hd : Size L d) (j : ZMod (L+3)) :
    freeK (honeyJ L) d (true,0) (false,2,j) ≤ 0.003904 := by
  have hv := hd.box
  have h0 : freeK (honeyJ L) d (true,0) (false,1,0) ≤ 0.01959 := by
    rw [DOS.kernel_symmetric honey_symm]
    simpa [honeyStep] using hd.edge_high (true,0) 1
  have hp := pass (i := (false,2,j)) (j := (true,0)) (k := (false,1,0)) (l := (false,3,-1))
    hd.pos 0.102 2.48
  suffices he : ∀ s, d < s → pole (false,2,j) (true,0) s ≤
      0.102*pole (false,1,0) (true,0) s + 2.48*pole (false,3,-1) (true,0) s + 0.000000001*Reverse.w 0 s by
    linarith only [hp he,(shellW hd).2,h0]
  intro s hs
  have hw := wide_of_size hd hs
  have h1 := (cmpB hw (by omega : L+3 ≤ 4*(L+3-(1+1))) j).1
  have h2 := (cmpB hw (by omega : L+3 ≤ 4*(L+3-(2+1))) (-1)).2 (.inr ⟨rfl,rfl⟩)
  have h3 := (cmpB hw (by omega : L+3 ≤ 4*(L+3-(0+1))) 0).2 (.inl ⟨rfl,rfl⟩)
  norm_num at h1 h2 h3
  rw [poleB hw.pos,poleB hw.pos,poleB hw.pos]
  apply absorb2 hw.pos (norm_nonneg _)
  linarith only [h1,h2,h3,interpolate (L+3) hw.pos,tiny_pos hw.pos]

end Axis

end Kondo
