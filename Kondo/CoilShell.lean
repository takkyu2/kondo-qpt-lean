module

public import Kondo.CoilRange
public import Kondo.CoilPacketsA
public import Kondo.CoilPacketsB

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


theorem shellI (hd : Size L d) (p : Bool) :
    0.001542 ≤ freeK (honeyJ L) d (p,0) (p,1,0) ∧
    freeK (honeyJ L) d (p,0) (p,1,0) ≤ 0.001782 := by
  obtain ⟨hm,hv,_⟩ := hd.half rfl
  have he (n : ℕ) (_hn : n < (L+3)/2) :
      A (L+3) n 1 0 = (-1:ℂ) * cI (L+3) n := by
    rw [realI,neg_one_mul]
  obtain ⟨hl,hu⟩ := rangeA hd rfl (packetI hm hv) p (by simp) he
  constructor <;> linarith only [hl,hu]

theorem shellC (hd : Size L d) (p : Bool) :
    0.000716 ≤ freeK (honeyJ L) d (p,0) (p,2,(-1)) ∧
    freeK (honeyJ L) d (p,0) (p,2,(-1)) ≤ 0.001659 := by
  obtain ⟨hm,hv,_⟩ := hd.half rfl
  have he (n : ℕ) (hn : n < (L+3)/2) :
      A (L+3) n 2 (-1) = (1:ℂ) * cC (L+3) n := by
    rw [realC (by omega),one_mul]
  obtain ⟨hl,hu⟩ := rangeA hd rfl (packetC hm hv) p (by simp) he
  constructor <;> linarith only [hl,hu]

theorem shellE (hd : Size L d) :
    0.000409 ≤ freeK (honeyJ L) d (true,0) (false,2,0) ∧
    freeK (honeyJ L) d (true,0) (false,2,0) ≤ 0.000422 := by
  obtain ⟨hm,hv,_⟩ := hd.half rfl
  have he (n : ℕ) (hn : n < (L+3)/2) :
      B (L+3) n 2 0 = (-1:ℂ) * cE (L+3) n := by
    rw [realE (by omega),neg_one_mul]
  obtain ⟨hl,hu⟩ := rangeB hd rfl (packetE hm hv) (by simp) he
  constructor <;> linarith only [hl,hu]

theorem shellV (hd : Size L d) :
    0.007110 ≤ freeK (honeyJ L) d (true,0) (false,1,1) ∧
    freeK (honeyJ L) d (true,0) (false,1,1) ≤ 0.007276 := by
  obtain ⟨hm,hv,_⟩ := hd.half rfl
  have he (n : ℕ) (hn : n < (L+3)/2) :
      B (L+3) n 1 1 = (-1:ℂ) * cV (L+3) n := by
    rw [realV (by omega),neg_one_mul]
  obtain ⟨hl,hu⟩ := rangeB hd rfl (packetV hm hv) (by simp) he
  constructor <;> linarith only [hl,hu]

theorem shellW (hd : Size L d) :
    0.000625 ≤ freeK (honeyJ L) d (true,0) (false,3,(-1)) ∧
    freeK (honeyJ L) d (true,0) (false,3,(-1)) ≤ 0.000768 := by
  obtain ⟨hm,hv,_⟩ := hd.half rfl
  have he (n : ℕ) (hn : n < (L+3)/2) :
      B (L+3) n 3 (-1) = (1:ℂ) * cW (L+3) n := by
    rw [realW (by omega),one_mul]
  obtain ⟨hl,hu⟩ := rangeB hd rfl (packetW hm hv) (by simp) he
  constructor <;> linarith only [hl,hu]

theorem shellZ (hd : Size L d) :
    0.001214 ≤ freeK (honeyJ L) d (true,0) (false,2,1) ∧
    freeK (honeyJ L) d (true,0) (false,2,1) ≤ 0.001320 := by
  obtain ⟨hm,hv,_⟩ := hd.half rfl
  have he (n : ℕ) (hn : n < (L+3)/2) :
      B (L+3) n 2 1 = (1:ℂ) * cZ (L+3) n := by
    rw [realZ (by omega),one_mul]
  obtain ⟨hl,hu⟩ := rangeB hd rfl (packetZ hm hv) (by simp) he
  constructor <;> linarith only [hl,hu]

end Coil

end Kondo
