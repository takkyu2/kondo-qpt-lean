module

public import Kondo.CoilShift
public import Kondo.CoilLocal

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


theorem layer (n p : ℕ) (hp : n+1+p<N) (i : ZMod N) (j : ZMod N) :
    let f := fun t : ZMod N => (t,i)
    let A := fun t => chi (p:ZMod N) j (f t)
    let r := fun t => (rev (f t) : ℂ)
    let b := fun t => honeyF (f t)
    9*(p:ℂ)*(∑ t, A t * r t^(n+1)) =
    ((n:ℂ)+1)*∑ t, A t * (b t*conj (root t)-conj (b t)*root t) * r t^n := by
  intro f A r b
  have hc (t : ZMod N) : A t = conj (root t ^ p) * conj (root (i*j)) := chi_cast p j (t,i)
  have hr (t : ZMod N) : r t = amp (1+root i) (root t) := (amp_rev (t,i)).symm
  have hb (t : ZMod N) : b t = (1+root i)+root t := by simp [b,honeyF,f,add_right_comm]
  have hx := congrArg (fun z => z*conj (root (i*j))) (single n p (1+root i) hp)
  simp only [hc,hr,hb,Finset.sum_mul,Finset.mul_sum] at hx ⊢
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hx

theorem balance (n p : ℕ) (hp : n+1+p<N) (j : ZMod N) :
    9*(p:ℂ)*even N (symb (n+1)) p j =
    ((n:ℂ)+1)*(odd N (symb n) (p+1) j - odd N (symb n) (1-p) (-j)) := by
  rw [show (1-p:ZMod N)= -(p-1:ZMod N) by ring,backwards]
  simp only [odd,even,four,← sub_div,← mul_div_assoc,← sum_sub_distrib]
  congr 1
  simp only [Grid,Torus,Fintype.sum_prod_type]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he := layer n p hp i j
  simp only [Finset.mul_sum] at he
  simp only [chi_succ,chi_pred,radial,symb,Complex.ofReal_pow]
  refine he.trans ?_
  exact sum_congr rfl (fun _ _ => by ring)

end Coil

end Kondo
