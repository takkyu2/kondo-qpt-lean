module

public import Kondo.BlochChar
public import Kondo.RevGrid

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

def mon (p q : ℕ) (x : ℂ) := x^p * conj (x^q)
def amp (a x : ℂ) := (1-(a+x)*conj (a+x)/9)

theorem shift_mon (hp : p < N) (hq : q < N) (hu : ‖u‖=1) :
    ∑ j : ZMod N, mon p q (u*root j) = ∑ j : ZMod N, mon p q (root j) := by
  have he (j : ZMod N) : mon p q (u*root j) =
      mon p q u * (root j ^ p * conj (root j ^ q)) := by
    simp only [mon,mul_pow,map_mul]
    ring
  simp only [he,← Finset.mul_sum]
  simp only [mon,Trinomial.ortho hp hq]
  split_ifs with h
  · subst q
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hu,one_pow]
    simp
  simp

def tot (N n p q : ℕ) [NeZero N] (a u : ℂ) :=
  ∑ j : ZMod N, mon p q (u*root j) * amp a (u*root j)^n

theorem mon_step (n p q : ℕ) (a x : ℂ) :
    mon p q x*amp a x^(n+1) =
      mon p q x*amp a x^n*(1-a*conj a/9)
        - mon (p+1) q x*amp a x^n*(conj a/9)
        - mon p (q+1) x*amp a x^n*(a/9)
        - mon (p+1) (q+1) x*amp a x^n*(1/9) := by
  rw [pow_succ (amp _ _)]
  simp only [mon,pow_succ x,map_mul]
  unfold amp
  rw [map_add]
  ring

theorem tot_step (N n p q : ℕ) [NeZero N] (a u : ℂ) :
    tot N (n+1) p q a u =
      tot N n p q a u*(1-a*conj a/9)
        - tot N n (p+1) q a u*(conj a/9)
        - tot N n p (q+1) a u*(a/9)
        - tot N n (p+1) (q+1) a u*(1/9) := by
  simp only [tot,mon_step,sum_sub_distrib,← Finset.sum_mul]

theorem tot_unit (hu : ‖u‖ = 1) (a : ℂ) (hp : n+p < N) (hq : n+q < N) :
    tot N n p q a u = tot N n p q a 1 := by
  induction n generalizing p q with
  | zero =>
    simp only [tot,pow_zero,mul_one,one_mul]
    exact shift_mon (by omega) (by omega) hu
  | succ n ih =>
    rw [tot_step,tot_step,ih (by omega : n+p < N) (by omega : n+q < N),
      ih (by omega : n+(p+1)<N) (by omega : n+q<N),
      ih (by omega : n+p<N) (by omega : n+(q+1)<N),
      ih (by omega : n+(p+1)<N) (by omega : n+(q+1)<N)]

end Radial

end Kondo
