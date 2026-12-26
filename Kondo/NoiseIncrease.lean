module

public import Kondo.NoisePath
public import Kondo.NoiseRate
public import Kondo.NoiseVariation

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick

variable {I J D V : Type} {C : I → I → ℝ} {G H : List I → ℝ}
  {p : J → I} {a : J → ℝ} {K : J → J → ℝ} {W : List J}
  {r s b m t : ℝ}

/-- With free covariance fixed, only the error in the Wick recursion
contributes to the derivative. A product of scalar prices integrates
the sum over choices of the differentiated leg. -/
theorem increase (p : J → I) (a : J → ℝ) (K : J → J → ℝ)
    (hc : ∀ x y, C y x = -C x y) (hs : Skew G) (W : List J)
    (ha : ∀ i, 0 ≤ a i)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x (w : List J), w.length+1 = W.length →
      |mix p (fun i => t*a i) (path p a K C t) w (remainder C G x)| ≤ m*r*price b (t*r) a w) :
    |mix p a K W G - G [] * pf (path p a K C 0) W| ≤ m*(price b r a W-b^W.length) := by
  have hd (t : ℝ) :
      HasDerivAt (fun z => m*price b (z*r) a W) (m*(rate b (t*r) a W*r)) t := by
    have hh : HasDerivAt (fun z => z*r) r t := by simpa using (hasDerivAt_id' t).mul_const r
    exact ((price_deriv b a W (t*r)).comp t hh).const_mul m
  have hh := variation (trace_deriv p a K hc hs W) hd
  have hv (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      |flux p a (fun i => t*a i) (path p a K C t) C G W| ≤ m*(rate b (t*r) a W*r) := by
    rw [show m*(rate b (t*r) a W*r) = m*r*rate b (t*r) a W by ring]
    apply pick_bound
    intro i w hw
    rw [abs_mul,abs_of_nonneg (ha i)]
    exact (mul_le_mul_of_nonneg_left (h t ht (p i) w hw) (ha i)).trans_eq (by ring)
  have he := hh hv
  simp only [path_one,one_mul,zero_mul,mix_pure,price,add_zero,weight_const] at he
  rw [mul_sub]
  exact he

end Noise

end Kondo
