module

public import Kondo.ReefSpots
public import Kondo.AxisUniform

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

def unitFee (L : ℕ) (d : ℝ) := Infra.count (freeK (honeyJ L) d)/10000

theorem same_min (hd : Size L d) {s : Spot} (hs : s ∈ sameSide) :
    unitFee L d * s.1 ≤ linkA L d (s.2.1) (s.2.2) := by
  have hr := (Radial.parameters hd).2.2.2.2.2.2
  have hp := permA (L := L) hd.pos
  simp only [sameSide,List.mem_append,mem_three,mem_six] at hs
  unfold unitFee
  rcases hs with (⟨hw,h⟩|⟨hw,h⟩)|⟨hw,h⟩ <;>
    have hh := h.map (fun n : ℤ => (n:ZMod (L+3))) <;> push_cast at hh <;> rw [hw]
  · rw [hp.hex (by ring) hh,linkA]
    push_cast
    linarith only [hr,(Coil.shellI hd true).1]
  · rw [hp.tri (by ring) hh,hp.turn (-1) (-1),
      show (0:ZMod (L+3))-(-1)-(-1)=2 by ring,linkA]
    push_cast
    linarith only [hr,(Coil.shellC hd true).1]
  rw [hp.tri (by ring) hh,← flipA hd.pos,hp.turn (-1) (-1),
    show (0:ZMod (L+3))-(-1)-(-1)=2 by ring,linkA]
  push_cast
  linarith only [hr,(Coil.shellC hd true).1]

theorem across_min (hd : Size L d) {s : Spot} (hs : s ∈ across) :
    unitFee L d * s.1 ≤ linkB L d (s.2.1) (s.2.2) := by
  have hr := (Radial.parameters hd).2.2.2.2.2.2
  have hp := permB (L := L) hd.pos
  simp only [across,List.mem_append,mem_three,mem_six] at hs
  unfold unitFee
  rcases hs with (((⟨hw,h⟩|⟨hw,h⟩)|⟨hw,h⟩)|⟨hw,h⟩)|⟨hw,h⟩ <;>
    have hh := h.map (fun n : ℤ => (n:ZMod (L+3))) <;> push_cast at hh <;> rw [hw] <;> push_cast
  · rw [hp.tri (by ring) hh,linkB,DOS.kernel_symmetric honey_symm]
    have he : 0.01949 ≤ freeK (honeyJ L) d (false,0,0) (true,0) := by
      simpa [honeyStep] using hd.edge_low (true,0) 0
    linarith only [hr,he]
  · rw [hp.tri (by ring) hh,linkB]
    linarith only [hr,(Coil.shellV hd).1]
  · rw [hp.hex (by ring) hh,linkB]
    linarith only [hr,(Coil.shellE hd).1]
  · rw [hp.hex (by ring) hh,linkB]
    linarith only [hr,(Coil.shellZ hd).1]
  rw [hp.tri (by ring) hh,hp.turn (-1) (-1),
    show (1:ZMod (L+3))-(-1)-(-1)=3 by ring,linkB]
  linarith only [hr,(Coil.shellW hd).1]

end Reef

end Kondo
