module

public import Kondo.CubeMode
public import Kondo.FreqCode

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

variable {m : ℕ}

def halfTurn (m : ℕ) : Period m := ↑(2*m+3)

theorem turn_phase : root (halfTurn m) = -1 := by
  have h0 : halfTurn m ≠ 0 := by
    rw [halfTurn,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h2 : halfTurn m + halfTurn m = 0 := by
    rw [halfTurn,← Nat.cast_add,show 2*m+3+(2*m+3) = 4*m+6 by omega]
    exact ZMod.natCast_self _
  have he : root (halfTurn m) ≠ 1 := by
    rw [← root_zero (N := 4*m+6)]
    exact fun h => h0 (ZMod.injective_stdAddChar h)
  have ht : root (halfTurn m) ^ 2 = 1 := by rw [sq,← root_add,h2,root_zero]
  exact (sq_eq_one_iff.mp ht).resolve_left he

def shifted (i : Period m) := ((2:ℕ):Period m) * i + halfTurn m

def bin (i : Period m) := arc (shifted i) / 2

theorem bin_lt (i : Period m) : bin i < m+2 := by
  have h := arc_half (shifted i)
  unfold bin arc
  omega

theorem bin_arc (i : Period m) : arc (shifted i) = 2*bin i + 1 := by
  let d := ZMod.castHom (show 2 ∣ 4*m+6 by omega) (ZMod 2)
  have hd : d (shifted i) = 1 := by
    rw [shifted,halfTurn,map_add,map_mul,map_natCast,map_natCast]
    push_cast
    have h2 : (2:ZMod 2) = 0 := by decide
    rw [h2,zero_mul,zero_mul]
    decide
  have hq : d (nearZero (shifted i)) = 1 := by
    unfold nearZero
    split
    · exact hd
    rw [map_neg,hd]
    decide
  have h : (↑(arc (shifted i)) : ZMod 2) = 1 := by
    rw [← map_natCast d,arc,ZMod.natCast_zmod_val,hq]
  have h1 := congrArg ZMod.val h
  rw [ZMod.val_natCast,show (1:ZMod 2).val = 1 by rfl] at h1
  unfold bin
  omega

theorem bin_rad (i : Period m) :
    4 * (2*(bin i:ℝ) + 1) ≤ ((↑(4*m+6)):ℝ) * rad i := by
  have hh := chord (shifted i)
  rw [bin_arc,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,shifted,
    root_add,turn_phase,root_multiple,mul_neg_one,neg_sub_left, norm_neg] at hh
  simpa [rad,add_comm] using hh

end DOS

end Kondo
