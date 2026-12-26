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


theorem awayA (hd : Size L d) (p : Bool) (hm : L+3 ≤ 4*(L+3-m))
    (hn : 2 ≤ m) (j : ZMod (L+3)) :
    freeK (honeyJ L) d (p,0) (p,m,j) ≤ 0.001662 := by
  have hp := pass (i := (p,m,j)) (j := (p,0)) (k := (p,2,-1)) (l := (p,2,-1)) hd.pos 1.001 0
  have hv := hd.box
  suffices he : ∀ s, d < s → pole (p,m,j) (p,0) s ≤
      1.001*pole (p,2,-1) (p,0) s + 0*pole (p,2,-1) (p,0) s + 0.000000001*Reverse.w 0 s by
    linarith only [hp he,(shellC hd p).2]
  intro s hs
  have hw := wide_of_size hd hs
  have h1 := (cmpA hw hm j).1
  have h2 := (cmpA hw (by omega : L+3 ≤ 4*(L+3-2)) (-1)).2 rfl rfl
  push_cast at h2
  have h3 := down (N := L+3) hw.pos massA (fun _ => (massA_bound hw.pos _).1) hn
  rw [poleA hw.pos,poleA hw.pos,zero_mul,add_zero]
  apply absorb hw.pos (norm_nonneg _)
  linarith only [h1,h2,h3,tiny_pos hw.pos]

theorem awayB (hd : Size L d) (hm : L+3 ≤ 4*(L+3-(m+1)))
    (hn : 2 ≤ m) (j : ZMod (L+3)) :
    freeK (honeyJ L) d (true,0) (false,↑(m+1:ℕ),j) ≤ 0.000769 := by
  have hp := pass (i := (false,↑(m+1:ℕ),j)) (j := (true,0)) (k := (false,3,-1)) (l := (false,3,-1)) hd.pos 1.001 0
  have hv := hd.box
  suffices he : ∀ s, d < s → pole (false,↑(m+1:ℕ),j) (true,0) s ≤
      1.001*pole (false,3,-1) (true,0) s + 0*pole (false,3,-1) (true,0) s + 0.000000001*Reverse.w 0 s by
    linarith only [hp he,(shellW hd).2]
  intro s hs
  have hw := wide_of_size hd hs
  have h1 := (cmpB hw hm j).1
  have h2 := (cmpB hw (by omega : L+3 ≤ 4*(L+3-(2+1))) (-1)).2 (.inr ⟨rfl,rfl⟩)
  norm_num at h2
  have h3 := down (N := L+3) hw.pos massB (fun _ => (massB_bound hw.pos _).1) hn
  rw [poleB hw.pos,poleB hw.pos,zero_mul,add_zero]
  apply absorb hw.pos (norm_nonneg _)
  linarith only [h1,h2,h3,tiny_pos hw.pos]

end Axis

end Kondo
