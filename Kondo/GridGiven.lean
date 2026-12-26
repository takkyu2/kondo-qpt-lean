module

public import Kondo.GridData

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

open Routes
attribute [local irreducible] atoms table cells

theorem sum0 : (∑ e ∈ table, val e) = 59105652 := by
  have ht := raw_eq datum0
  norm_num at ht
  exact ht

theorem sum1 : (∑ e ∈ table, val e * ((e.1.1:ℝ)^2)) = 52794928 := by
  have ht := raw_eq datum1
  norm_num only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at ht
  exact ht

theorem sum2 : (∑ e ∈ table, val e * ((e.1.2.1:ℝ)^2)) = 52794928 := by
  have ht := raw_eq datum2
  norm_num only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at ht
  exact ht

theorem sum3 : (∑ e ∈ table, val e * ((e.1.2.2:ℝ)^2)) = 52794928 := by
  have ht := raw_eq datum3
  norm_num only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at ht
  exact ht

theorem sum4 : (∑ e ∈ table, val e * ((e.1.1:ℝ)^4)) = 478212352 := by
  have ht := raw_eq datum4
  norm_num only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at ht
  exact ht

theorem sum5 : (∑ e ∈ table, val e * ((e.1.2.1:ℝ)^4)) = 478212352 := by
  have ht := raw_eq datum5
  norm_num only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at ht
  exact ht

theorem sum6 : (∑ e ∈ table, val e * ((e.1.2.2:ℝ)^4)) = 478212352 := by
  have ht := raw_eq datum6
  norm_num only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at ht
  exact ht

theorem sum7 : (∑ e ∈ table, val e * ((e.1.1:ℝ)^2*(e.1.2.1:ℝ)^2)) = 122667680 := by
  have ht := raw_eq datum7
  norm_num only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at ht
  exact ht

theorem sum8 : (∑ e ∈ table, val e * ((e.1.1:ℝ)^2*(e.1.2.2:ℝ)^2)) = 122667680 := by
  have ht := raw_eq datum8
  norm_num only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at ht
  exact ht

theorem sum9 : (∑ e ∈ table, val e * ((e.1.2.1:ℝ)^2*(e.1.2.2:ℝ)^2)) = 122667680 := by
  have ht := raw_eq datum9
  norm_num only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at ht
  exact ht

end Grid

end Kondo
