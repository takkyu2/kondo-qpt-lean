module

public import Kondo.RadialShift

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}

def mixed (n : ℕ) (a b c x : ℂ) := (1-‖a+x‖^2/9)^n * ‖b+c*x‖^2

theorem mixed_c (n : ℕ) (a b c x : ℂ) (hx : ‖x‖=1) :
    (mixed n a b c x:ℂ) =
      mon 0 0 x*amp a x^n*(b*conj b+c*conj c) +
      mon 1 0 x*amp a x^n*(c*conj b) +
      mon 0 1 x*amp a x^n*(b*conj c) := by
  simp only [mixed,mon,amp,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,pow_zero,pow_one,
    map_one,show ∀ a : ℂ, (‖a‖:ℂ)^2 = a*conj a by
      intro a; rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow],
    map_add,map_mul]
  have hh : x*conj x=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hx]; norm_num
  linear_combination ((1-(a+x)*(conj a+conj x)/9)^n*c*conj c)*hh

theorem mixed_sum (n : ℕ) (a b c u : ℂ) (hu : ‖u‖=1) (N : ℕ) [NeZero N] :
    (↑(∑ i : ZMod N, mixed n a b c (u*root i)):ℂ) =
      tot N n 0 0 a u*(b*conj b+c*conj c) +
      tot N n 1 0 a u*(c*conj b) + tot N n 0 1 a u*(b*conj c) := by
  have he (i : ZMod N) := mixed_c n a b c (u*root i) (by rw [norm_mul,hu,root_norm,one_mul])
  simp only [Complex.ofReal_sum,he,sum_add_distrib,← Finset.sum_mul,tot]

theorem shift_mixed (hn : n+1 < N) (hu : ‖u‖=1) (a b c : ℂ) :
    (∑ i : ZMod N, mixed n a b c (u*root i)) = ∑ i : ZMod N, mixed n a b c (root i) := by
  apply Complex.ofReal_injective
  have hh := mixed_sum n a b c 1 norm_one N
  simp only [one_mul] at hh
  rw [mixed_sum _ _ _ _ _ hu,hh,tot_unit hu a (by omega : n+0<N) (by omega : n+0<N),
    tot_unit hu a hn (by omega : n+0<N),tot_unit hu a (by omega : n+0<N) hn]

end Radial

end Kondo
