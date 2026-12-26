module

public import Kondo.BlochEigen
public import Kondo.BlochCost

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bloch

open Real DOS Diffusion
open scoped ComplexConjugate

variable {N L : ℕ} [NeZero N] {x y a b z u v : ℂ} {s d g r t : ℝ}

def mass (v : Bool → ℂ) := ‖v false‖^2+‖v true‖^2

def energy (K : Honey L → Honey L → ℝ) (v : Bool → ℂ) (k : Point L) :=
  ∑ p : Bool, ∑ j, K (p,0) j * ‖v p-plane k v j‖^2

variable {K : Honey L → Honey L → ℝ} {v : Bool → ℂ} {k : Point L}

theorem column_mass (hk : Regular K r) (ht : Diffusion.Invariant (Matrix.of K))
    (v : Bool → ℂ) (k : Point L) (q : Bool) :
    (∑ p, ∑ y, K (p,0) (q,y)*‖plane k v (q,y)‖^2) = r*‖v q‖^2 := by
  have he (p : Bool) (y : Point L) : K (p,0) (q,y) = K (q,0) (p,-y) := by
    have hx := ht (-y) (q,y) (p,0)
    simp only [Matrix.of_apply,shiftBy,add_neg_cancel,zero_add] at hx
    exact (hk.sym _ _).trans hx.symm
  simp only [plane,norm_mul,phase_unit,mul_one,← Finset.sum_mul,he]
  have hu (p : Bool) : (∑ y, K (q,0) (p,-y)) = ∑ y, K (q,0) (p,y) :=
    Equiv.sum_comp (Equiv.neg _) (fun y => K (q,0) (p,y))
  have hh := hk.row (q,0)
  rw [Fintype.sum_prod_type] at hh
  simp only [hu,hh]

theorem align {V : Type} [Fintype V] (K : V → ℝ) (f : V → ℂ) (z : ℂ)
    (hr : ∑ i, K i = r) (he : (∑ i, (K i:ℂ)*f i) = (t:ℂ)*z) :
    (∑ i, K i*‖z-f i‖^2) =
      (r-2*t)*‖z‖^2 + ∑ i, K i*‖f i‖^2 := by
  have hmul (c : ℝ) (a : ℂ) : ((c:ℂ)*a).re = c*a.re := by simp
  have hx := congrArg Complex.re (congrArg (fun x : ℂ => z*conj x) he)
  simp only [map_sum,map_mul,Complex.conj_ofReal,Finset.mul_sum,
    mul_left_comm z (↑(_ : ℝ) : ℂ),Complex.re_sum,hmul,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re] at hx
  simp only [cross,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
    ← Finset.sum_mul,hr,mul_left_comm (_:ℝ) 2,← Finset.mul_sum]
  linarith only [hx]

end Bloch

end Kondo
