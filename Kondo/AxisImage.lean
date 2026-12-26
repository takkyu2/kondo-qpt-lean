module

public import Kondo.AxisRows
public import Kondo.AxisPeak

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


def image (N : ℕ) [NeZero N] (f : ℂ → ℕ → ℂ) (m : ℕ) (j : ZMod N) :=
  (∑ k : ZMod N, conj (root (k*j))*f (1+root k) m)/(N:ℂ)

theorem imageA (s : ℝ) (m : ℕ) (j : ZMod N) :
    partA s (m:ZMod N) j = image N (waveA N s) m j := by
  simp only [partA,even,four,chi,Bloch.phase,tone_rev,Fintype.card_prod,ZMod.card,
    Fintype.sum_prod_type,← Trinomial.root_pow,map_mul,Grid,Torus,image,waveA,evenLine,honeyF,
    Nat.cast_mul]
  rw [sum_comm]
  simp only [← mul_div_assoc,← Finset.sum_div,div_div,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [show (1:ℂ)+root i+root k=root i+(1+root k) by ring]
  ring

theorem imageB (s : ℝ) (m : ℕ) (j : ZMod N) :
    partB s (↑(m+1:ℕ)) j = image N (waveB N s) m j := by
  simp only [partB,odd,four,chi,Bloch.phase,tone_rev,Fintype.card_prod,ZMod.card,
    Fintype.sum_prod_type,← Trinomial.root_pow,map_mul,Grid,Torus,image,waveB,oddLine,honeyF,
    Nat.cast_mul]
  rw [sum_comm]
  simp only [← mul_div_assoc,← Finset.sum_div,div_div,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [show (1:ℂ)+root i+root k=root i+(1+root k) by ring]
  ring

end Axis

end Kondo
