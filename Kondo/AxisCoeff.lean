module

public import Kondo.CoilInvert
public import Kondo.ReturnRoot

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


def geomSum (N : ℕ) [NeZero N] (z : ℂ) (m : ℕ) :=
  ∑ i : ZMod N, conj (root i ^ m) * (1-z*root i)⁻¹

theorem geom_nz (hz : ‖z‖ < 1) : 1-z ≠ 0 := by
  intro hh
  have he := congrArg norm (sub_eq_zero.mp hh)
  rw [norm_one] at he
  exact hz.ne' he

theorem forward (hz : ‖z‖ < 1) (hm : m < N) :
    geomSum N z m = (N:ℂ)*(z^m/(1-z^N)) := by
  induction m with
  | zero => simpa [geomSum,div_eq_mul_inv] using inv_phase N z hz
  | succ m ih =>
    have he (i : ZMod N) :
        conj (root i ^ (m+1)) * (1-z*root i)⁻¹ =
        conj (root i ^ (m+1)) + z * (conj (root i ^ m) * (1-z*root i)⁻¹) := by
      have ht := geom_nz (by simpa using hz : ‖z*root i‖ < 1)
      rw [pow_succ,map_mul]
      field_simp
      linear_combination z*conj (root i^m) * (Radial.unit _ (root_norm i))
    unfold geomSum at *
    simp_rw [he]
    rw [sum_add_distrib,← Finset.mul_sum,ih (by omega),← map_sum,root_pow_sum _ hm,
      ite_eq_right (by omega),map_zero,pow_succ]
    ring

theorem backward (hz : ‖z‖ < 1) (hm : m < N) :
    (∑ i : ZMod N, conj (root i ^ m) * ((1-conj z*conj (root i))⁻¹-1)) =
      (N:ℂ)*((conj z)^(N-m)/(1-(conj z)^N)) := by
  simp only [mul_sub,mul_one,sum_sub_distrib,← map_sum,root_pow_sum _ hm]
  by_cases ht : m=0
  · subst m
    have he := congrArg (starRingEnd ℂ) (inv_phase N z hz)
    simp only [map_sum,map_inv₀,map_sub,map_one,map_mul,map_natCast,map_pow] at he
    have ha := geom_nz (show ‖conj z ^ N‖ < 1 by
      rw [norm_pow,Complex.norm_conj]; exact pow_lt_one₀ (norm_nonneg _) hz (NeZero.ne N))
    simp only [pow_zero,map_one,one_mul,he,ite_true,map_natCast,Nat.sub_zero]
    field_simp
    ring
  rw [ite_eq_right ht,map_zero,sub_zero]
  have hu (i : ZMod N) : conj (root i ^ m) = root i^(N-m) := by
    rw [Trinomial.root_pow,Trinomial.root_pow,← root_neg,Nat.cast_sub hm.le,ZMod.natCast_self]
    ring_nf
  have he := congrArg (starRingEnd ℂ) (forward hz (by omega : N-m<N))
  simp only [geomSum,map_sum,map_inv₀,map_sub,map_one,map_mul,map_natCast,map_div₀,map_pow,
    starRingEnd_self_apply] at he
  simpa only [hu] using he

end Axis

end Kondo
