module

public import Kondo.CoilCalc
public import Kondo.CoilExact
public import Kondo.RevValues
public import Kondo.RevTail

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

variable {b : ℕ → ℝ} {f : ℕ → ℕ} {x y r t : ℕ} {R : ℝ}

def feeA (n : ℕ) := wall n/(n+1:ℝ)/24
def feeB (n : ℕ) := wall (n+1)/108
def bill (b v : ℕ → ℝ) (m : ℕ) := ∑ n ∈ range m, conv b n * v n

def Start (b : ℕ → ℝ) (f : ℕ → ℕ) := ∀ i < 160, b i = val f i

theorem Start.code (h : Start b f) (hn : n < 160) :
    conv b n = pairSum f n/(9:ℝ)^n := by
  have he (i : ℕ) (hi : i ≤ n) : b i = f i / ((9:ℝ)^i*1) := by rw [mul_one,h i (by omega),val]
  rw [conv_formula _ _ _ he,one_pow,mul_one]

theorem Start.even (h : Start b f) :
    bill b feeA 160 = Reverse.weighted (evenCode f) 36 160 / (36:ℝ)^160 / 24 := by
  have ht := weighted_sum (evenCode f) (by decide : 0 < 36) 160
  simp only [Nat.cast_ofNat] at ht
  rw [bill,ht,Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hh : i+1 ∣ cb i := by rw [central]; exact Nat.succ_dvd_centralBinom _
  rw [h.code (mem_range.mp hi),feeA,wall_formula,evenCode,Nat.cast_mul,Nat.cast_div hh (by positivity),
    Nat.cast_add,Nat.cast_one,show (36:ℝ)^i=9^i*4^i by rw [← mul_pow]; norm_num]
  field_simp

theorem Start.odd (h : Start b f) :
    bill b feeB 160 = Reverse.weighted (oddCode f) 36 160 / (36:ℝ)^160 / 432 := by
  have ht := weighted_sum (oddCode f) (by decide : 0 < 36) 160
  simp only [Nat.cast_ofNat] at ht
  rw [bill,ht,Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [h.code (mem_range.mp hi),feeB,wall_formula,oddCode,Nat.cast_mul,pow_succ,
    show (36:ℝ)^i=9^i*4^i by rw [← mul_pow]; norm_num]
  field_simp
  ring

theorem Start.mass (h : Start b f) :
    (∑ n ∈ range 160, b n) = Reverse.weighted f 9 160 / (9:ℝ)^160 := by
  have ht := weighted_sum f (by decide : 0 < 9) 160
  simp only [Nat.cast_ofNat] at ht
  rw [ht]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem Start.mass2 (h : Start b f) :
    (∑ n ∈ range 160, conv b n) = Reverse.weighted (pairSum f) 9 160 / (9:ℝ)^160 := by
  have ht := weighted_sum (pairSum f) (by decide : 0 < 9) 160
  simp only [Nat.cast_ofNat] at ht
  rw [ht]
  exact sum_congr rfl fun i hi => h.code (mem_range.mp hi)

end Coil

end Kondo
