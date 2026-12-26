module

public import Kondo.DOSTail

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

variable {x : V} {e : D → ℝ} {w : D → V → ℂ}

theorem Modes.integral [Nonempty D] (h : Modes J x e w)
    (hj : ∀ i j, J i j = J j i) (hg : 0 < g) :
    (∫ s in Set.Ioi g, qSq J x s) ≤ 2 * avg (fun k => weak g (e k)) := by
  have hf (k : D) (_ : k ∈ univ) := (ceil_int hg (h.nonneg k)).1
  have hm : IntegrableOn (fun s => avg (fun k => ceiling (e k) s)) (Set.Ioi g) :=
    (integrable_finsetSum _ hf).div_const _
  apply (setIntegral_mono_on (qSq_int hj hg x) hm measurableSet_Ioi (fun s hs => ?_)).trans
  · simp only [avg,integral_div,integral_finsetSum _ hf]
    rw [← mul_div_assoc,Finset.mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum fun k _ => (ceil_int hg (h.nonneg k)).2)
      (by positivity)
  have hs' := hg.trans hs
  rw [h.q hj hs']
  exact avg_mono fun k => pole_ceil hs' (h.nonneg k)

theorem Modes.bound [Nonempty D] (h : Modes J x e w)
    (hj : ∀ i j, J i j = J j i) (hg : 0 < g)
    (hb : avg (fun k => weak g (e k)) ≤ P) :
    g*qSq J x g ≤ P ∧ kernelNorm J g x ≤ P := by
  constructor
  · rw [h.q hj hg,avg_scale]
    exact (avg_mono (f := fun k => g * (g^2+e k^2)⁻¹)
      (fun k => weak_sa hg (e k))).trans hb
  have hp : 0 ≤ P := le_trans (div_nonneg (sum_nonneg fun k _ => weak_nn hg (e k))
    (by positivity : 0 ≤ (Fintype.card D : ℝ))) hb
  have h0 : 0 ≤ ∫ s in Set.Ioi (2*g), qSq J x s :=
    integral_nonneg (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
  have hi := (h.integral hj hg).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  have ht := tails_qSq hj hg x
  rw [tails,Nat.cast_ofNat,div_eq_iff Real.pi_pos.ne'] at ht
  apply le_of_mul_le_mul_right _ Real.pi_pos
  linarith only [ht,h0,hi,mul_le_mul_of_nonneg_right Real.pi_gt_three.le hp,hp]

end DOS

end Kondo
