module

public import Kondo.NoiseTest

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


theorem pick_rate {F : J → List J → ℝ} (W : List J)
    (h : ∀ i (w : List J), W.Perm (i::w) → |F i w| ≤ m * (a i * price b t a w)) :
    |pick W F| ≤ m*rate b t a W := by
  induction W generalizing F m with
  | nil => simp [rate]
  | cons i W ih =>
    rw [pick_cons]
    have hh := ih (F := fun j w => F j (i::w)) (m := m*(b+t*a i)) (fun j w hw =>
      (h j (i::w) ((List.Perm.cons i hw).trans (List.Perm.swap j i w))).trans_eq (by rw [price,weight_cons];ring))
    refine (abs_sub _ _).trans ((add_le_add (h i W (.refl _)) hh).trans_eq ?_)
    change _ = m*(a i*price b t a W + (b+t*a i)*rate b t a W)
    ring

theorem perm_increase (p : J → I) (a : J → ℝ) (K : J → J → ℝ)
    (hc : ∀ x y, C y x = -C x y) (hs : Skew G) (W : List J)
    (ha : ∀ i, 0 ≤ a i)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i (w : List J), W.Perm (i::w) →
      |mix p (fun i => t*a i) (path p a K C t) w (remainder C G (p i))| ≤ m*r*price b (t*r) a w) :
    |mix p a K W G - G [] * pf (path p a K C 0) W| ≤ m*(price b r a W-b^W.length) := by
  have hd (t : ℝ) :
      HasDerivAt (fun z => m*price b (z*r) a W) (m*(rate b (t*r) a W*r)) t := by
    have hh : HasDerivAt (fun z => z*r) r t := by simpa using (hasDerivAt_id' t).mul_const r
    exact ((price_deriv b a W (t*r)).comp t hh).const_mul m
  have hh := variation (trace_deriv p a K hc hs W) hd
  have hv (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      |flux p a (fun i => t*a i) (path p a K C t) C G W| ≤ m*(rate b (t*r) a W*r) := by
    rw [show m*(rate b (t*r) a W*r) = m*r*rate b (t*r) a W by ring]
    apply pick_rate
    intro i w hw
    rw [abs_mul,abs_of_nonneg (ha i)]
    exact (mul_le_mul_of_nonneg_left (h t ht i w hw) (ha i)).trans_eq (by ring)
  have he := hh hv
  simp only [path_one,one_mul,zero_mul,mix_pure,price,add_zero,weight_const] at he
  rw [mul_sub]
  exact he

end Noise

end Kondo
