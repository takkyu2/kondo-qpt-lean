module

public import Kondo.CoilApprox

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Coil

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d : ℝ} {u a : ℂ}


variable {b : ℕ → ℝ} {lo hi : ℝ} {i j : ZMod (L+3)} {ε : ℂ}

theorem rangeA (hd : Size L d) (hm : m = (L+3)/2) (hp : Packet b m feeA lo hi)
    (p : Bool) (he : ‖ε‖=1) (hc : ∀ n < m, A (L+3) n i j = ε * b n) :
    lo-0.000002 ≤ freeK (honeyJ L) d (p,0) (p,i,j) ∧
    freeK (honeyJ L) d (p,0) (p,i,j) ≤ hi+0.000002 := by
  apply even_gate.window hp hd hm
  intro s hs
  obtain ⟨hl,hu⟩ := even_gate.cost hp (sq_nonneg s) (fun i j => w_even i j s)
  obtain ⟨ha,hb⟩ := abs_le.mp (truncA hs p he hc)
  constructor <;> linarith only [ha,hb,hl,hu]

theorem rangeB (hd : Size L d) (hm : m = (L+3)/2) (hp : Packet b m feeB lo hi)
    (he : ‖ε‖=1) (hc : ∀ n < m, B (L+3) n i j = ε * b n) :
    lo-0.000002 ≤ freeK (honeyJ L) d (true,0) (false,i,j) ∧
    freeK (honeyJ L) d (true,0) (false,i,j) ≤ hi+0.000002 := by
  apply odd_gate.window hp hd hm
  intro s hs
  have ht (i j : ℕ) : 1*(w i s*w j s) = shifted (i+j) s := by
    unfold shifted
    linarith only [w_odd i j s]
  obtain ⟨hl,hu⟩ := odd_gate.cost hp zero_le_one ht
  obtain ⟨ha,hb⟩ := abs_le.mp (truncB hs he hc)
  constructor <;> linarith only [ha,hb,hl,hu]

end Coil

end Kondo
