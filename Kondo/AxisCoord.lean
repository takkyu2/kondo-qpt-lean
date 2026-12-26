module

public import Kondo.AxisPerm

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


def coord (i : ZMod N) : ℤ := if N ≤ 4*(N-i.val) then i.val else (i.val:ℤ)-N

theorem coord_val (i : ZMod N) : (coord i : ZMod N) = i := by
  rw [coord]
  split <;> simp

theorem coord_min (i : ZMod N) : -(N:ℤ) < 4*coord i := by
  have h := i.val_lt
  rw [coord]
  split <;> omega

theorem outside (i : ZMod N) (hn : n ≤ coord i) :
    n ≤ i.val ∧ N ≤ 4*(N-i.val) := by
  have h := i.val_lt
  rw [coord] at hn
  split at hn <;> omega

theorem coord_sum (hN : 10 < N) {a : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    {i j k : ZMod N} (hk : k = ↑a-i-j)
    (h1 : coord i ≤ 2) (h2 : coord j ≤ 2) (h3 : coord k ≤ 2) :
    coord i+coord j+coord k=a := by
  have he : (↑(coord i+coord j+coord k-a) : ZMod N) = 0 := by
    rw [Int.cast_sub,Int.cast_add,Int.cast_add,coord_val,coord_val,coord_val,hk]
    ring
  have hv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
  rw [Int.natAbs_natCast] at hv
  have hi := coord_min i
  have hj := coord_min j
  have hu := coord_min k
  by_contra hh
  have ht := Nat.le_of_dvd (by omega) hv
  omega

theorem region {f : ZMod N → ZMod N → ℝ} {a : ℤ}
    (hN : 10 < N) (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : Perm f ↑a)
    (hn : n ≤ 3) (hu : ∀ m, n ≤ m → N ≤ 4*(N-m) → ∀ j, f m j ≤ t) (i j : ZMod N) :
    f i j ≤ t ∨ ∃ x y : ℤ, i=↑x ∧ j=↑y ∧ x<n ∧ y<n ∧ a-x-y<n := by
  have hd (i j : ZMod N) (hi : n ≤ coord i) : f i j ≤ t := by
    obtain ⟨hb,hc⟩ := outside i hi
    simpa only [ZMod.natCast_zmod_val] using hu i.val hb hc j
  let k := (a:ZMod N)-i-j
  by_cases h1 : n ≤ coord i
  · exact .inl (hd _ _ h1)
  by_cases h2 : n ≤ coord j
  · exact .inl ((hp.swap _ _).trans_le (hd _ _ h2))
  by_cases h3 : n ≤ coord k
  · exact .inl ((hp.turn _ _).trans_le (hd _ _ h3))
  have he := coord_sum hN ha ha' (show k = (a:ZMod N)-i-j from rfl) (by omega) (by omega) (by omega)
  exact .inr ⟨coord i,coord j,(coord_val i).symm,(coord_val j).symm,by omega,by omega,by omega⟩

end Axis

end Kondo
