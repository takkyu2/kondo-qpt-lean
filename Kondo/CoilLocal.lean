module

public import Kondo.CoilChar
public import Kondo.CoilParts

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


theorem chi_cast (i : ℕ) (j : ZMod N) (k : Grid N) :
    chi (i:ZMod N) j k = conj (root k.1 ^ i) * conj (root (k.2*j)) := by
  rw [chi,Bloch.phase,Trinomial.root_pow,map_mul]

theorem amp_rev (k : Grid N) : amp (1+root k.2) (root k.1) = (rev k : ℂ) := by
  rw [amp,add_right_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp [rev,band,honeyF]

theorem drive (n p : ℕ) (a : ℂ) (N : ℕ) [NeZero N] :
    drift N n 0 p a =
    ∑ j : ZMod N, conj (root j^p) *
      ((a+root j)*conj (root j)-conj (a+root j)*root j) * amp a (root j)^n := by
  simp only [drift,tot,mon,one_mul,pow_zero,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ,map_mul,map_add]
  ring

theorem single (n p : ℕ) (a : ℂ) (hp : n+1+p<N) :
    (9*(p:ℂ))*(∑ j : ZMod N, conj (root j^p)*amp a (root j)^(n+1)) =
      ((n:ℂ)+1)*∑ j : ZMod N, conj (root j^p) *
        ((a+root j)*conj (root j)-conj (a+root j)*root j) * amp a (root j)^n := by
  rw [← drive]
  have he := parts a (by omega : n+1+0 < N) hp
  simpa only [grad,Nat.cast_zero,sub_zero,tot,one_mul,mon,pow_zero] using he

end Coil

end Kondo
