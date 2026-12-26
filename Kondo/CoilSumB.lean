module

public import Kondo.CoilSumA
public import Kondo.RevOff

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

theorem sum_delta (hu : ∀ i, 160 ≤ i → b i ≤ R*Reverse.delta N i)
    (hn : 160 ≤ n) (hw : 161 < N) (hR : 0 ≤ R) :
    (∑ i ∈ range n, b i) ≤ (∑ i ∈ range 160, b i)+R*0.011 := by
  have he : (∑ i ∈ range n, b i)+R*mom N n ≤ (∑ i ∈ range 160, b i)+R*mom N 160 := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      rw [sum_range_succ]
      have hh := hu i hi
      unfold Reverse.delta at hh
      linarith only [hh,ih]
  have ht := mom_small le_rfl (by omega : 160 < N) hw
  linarith only [he,mul_le_mul_of_nonneg_left ht hR,mul_nonneg hR (mom_nn N n)]

theorem tailB (hb : ∀ i, 0 ≤ b i) (hn : 160 ≤ n) :
    bill b feeB n ≤ bill b feeB 160 +
      ((∑ i ∈ range n, b i)^2-(∑ i ∈ range 160, conv b i))*0.04457/108 := by
  have hh : bill b feeB n - 0.04457/108*(∑ i ∈ range n, conv b i) ≤
      bill b feeB 160 - 0.04457/108*(∑ i ∈ range 160, conv b i) := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have ht := mul_le_mul_of_nonneg_left ((wall_anti (by omega : 160 ≤ n+1)).trans wall_cap) (nn_conv hb n)
      unfold bill at *
      rw [sum_range_succ,sum_range_succ _ n,feeB]
      linarith only [ht,ih]
  linarith only [hh,(Reverse.bounds b hb n).1]

end Coil

end Kondo
