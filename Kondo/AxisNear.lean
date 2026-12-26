module

public import Kondo.AxisOrbit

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


variable {i j : ZMod (L+3)}

theorem aa (hd : Size L d) (h0 : (i,j) ≠ (0,0)) :
    linkA L d i j ≤ 0.001782 := by
  have hv := hd.box
  have ht (m : ℕ) (hn : 2 ≤ m) (hm : L+3 ≤ 4*(L+3-m)) (j : ZMod (L+3)) :
      linkA L d m j ≤ 0.001782 :=
    (awayA hd true hm hn j).trans (by norm_num)
  have hp := permA (L := L) hd.pos
  rcases region (N := L+3) (n := 2) (f := linkA L d) (a := 0) (by omega) le_rfl (by decide) (by simpa using hp) (by decide) ht i j with
    hh|⟨x,y,rfl,rfl,hx,hy,hz⟩
  · exact hh
  rcases nearA hx hy hz with ⟨rfl,rfl⟩|he|he
  · simp at h0
  · have hh := he.map (fun n : ℤ => (n:ZMod (L+3)))
    push_cast at hh
    rw [hp.tri (by ring) hh,← flipA hd.pos,hp.turn (-1) (-1),
      show (0:ZMod (L+3))-(-1)-(-1)=2 by ring]
    exact (shellC hd true).2.trans (by norm_num)
  have hh := he.map (fun n : ℤ => (n:ZMod (L+3)))
  push_cast at hh
  rw [hp.hex (by ring) hh]
  exact (shellI hd true).2

theorem ab (hd : Size L d) (i j : ZMod (L+3)) :
    linkB L d i j ≤ 0.00132 ∨
    (Tri 0 1 i j ∧ linkB L d i j ≤ 0.01959) ∨
    (Tri 1 (-1) i j ∧ linkB L d i j ≤ 0.007276) ∨
    (Tri 2 (-3) i j ∧ linkB L d i j ≤ 0.003904) := by
  have hv := hd.box
  have ht (m : ℕ) (hn : 3 ≤ m) (hm : L+3 ≤ 4*(L+3-m)) (j : ZMod (L+3)) :
      linkB L d m j ≤ 0.00132 := by
    cases m with
    | zero => omega
    | succ m => exact (awayB hd hm (by omega) j).trans (by norm_num)
  have hp := permB (L := L) hd.pos
  rcases region (N := L+3) (n := 3) (f := linkB L d) (a := 1) (by omega) (by decide) le_rfl (by simpa using hp) (by decide) ht i j with
    hh|⟨x,y,rfl,rfl,hx,hy,hz⟩
  · exact .inl hh
  rcases nearB hx hy hz with he|he|he|he|he <;>
    have hh := he.map (fun n : ℤ => (n:ZMod (L+3))) <;> push_cast at hh
  · refine .inr (.inl ⟨hh,?_⟩)
    rw [hp.tri (by ring) hh,linkB,DOS.kernel_symmetric honey_symm]
    simpa [honeyStep] using hd.edge_high (true,0) 0
  · refine .inr (.inr (.inl ⟨hh,?_⟩))
    rw [hp.tri (by ring) hh]
    exact (shellV hd).2
  · refine .inr (.inr (.inr ⟨hh,?_⟩))
    rw [hp.tri (by ring) hh]
    exact middleB hd 2
  · left
    rw [hp.hex (by ring) hh]
    exact (shellE hd).2.trans (by norm_num)
  left
  rw [hp.hex (by ring) hh]
  exact (shellZ hd).2.trans (by norm_num)

end Axis

end Kondo
