module

public import Kondo.TableLimit
public import Kondo.TableSequence

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ}

variable {X : Type}

def blocks (D : X → Op V) (z : List X) (t : ℝ) :=
  backwards (fun x => 1 + t • D x) z

@[simp] theorem blocks_zero (D : X → Op V) (z : List X) : blocks D z 0 = 1 := by
  induction z with
  | nil => simp [blocks,backwards]
  | cons x z ih =>
    rw [blocks,backwards_cons,← blocks,ih,zero_smul,add_zero,one_mul]

theorem blocks_deriv (D : X → Op V) (z : List X) :
    HasDerivAt (blocks D z) (z.map D).sum 0 := by
  induction z with
  | nil => simpa [blocks,backwards] using! hasDerivAt_const (0:ℝ) (1:Op V)
  | cons x z ih =>
    have h : HasDerivAt (fun t : ℝ => (1 : Op V) + t • D x) (D x) 0 := by
      simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (D x)).const_add (1:Op V))
    have he : blocks D (x::z) = fun t => blocks D z t * (1+t • D x) :=
      funext fun t => backwards_cons _ _ _
    rw [he,List.map_cons,List.sum_cons]
    simpa [add_comm] using! ih.mul h

theorem site_deriv (A : Op V) (D : V → Op V) :
    HasDerivAt (fun t : ℝ => exp (t • A) * blocks D (siteList V) t) (A + ∑ i, D i) 0 := by
  have ha := hasDerivAt_exp_smul_const A (0:ℝ)
  have he : ((siteList V).map D).sum = ∑ i, D i := by
    rw [← List.sum_toFinset D (show (siteList V).Nodup from nodup_toList _)]
    simp [siteList]
  simpa only [zero_smul,exp_zero,one_mul,mul_one,blocks_zero,he] using!
    ha.mul (blocks_deriv D (siteList V))

theorem lie_product (A : Op V) (D : V → Op V) :
    Tendsto (fun n : ℕ => (exp (((1:ℝ)/n) • A) * blocks D (siteList V) (1/n))^n)
      atTop (𝓝 (exp (A + ∑ i, D i))) :=
  product_limit (site_deriv A D) (by simp)

end Gas

end Kondo
