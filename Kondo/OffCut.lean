module

public import Kondo.CrossFreq

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {g u d s m k b T : ℝ} {A : Op V} {ω : Op V →ₗ[ℝ] ℝ}

def corrLeg (ω : Op V →ₗ[ℝ] ℝ) (o : V → ℕ) (j : V) (t : Bool) (i l : V) :=
  ω ((c o i t)ᵀ * c o l t * atSite j locZ)

theorem corr_eq (ω : Op V →ₗ[ℝ] ℝ) (o : V → ℕ) (i l j : V) (t : Bool) :
    ω ((localLine o j t i)ᵀ * electrons o t l) = corrLeg ω o j t i l := by
  rw [localLine,electrons,transpose_mul,lift_transpose,z_trans,mul_assoc,z_c,← mul_assoc]
  rfl

namespace Levels

variable (L : Levels A)

theorem off_cut (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hd : 0 < d) (ht : 0 ≤ T) (htd : T ≤ d/2) (he : Eom A o J g u)
    (i l j : V) (t : Bool)
    (hm : L.equilibrium T (atSite j locZ) = 0)
    (hl : LineBound L (L.eqm T) o g u m k) :
    |corrLeg (L.equilibrium T) o j t i l -
      tails d (L.chi (L.eqm T) (localLine o j t i) (electrons o t l))| ≤
        (lowLoss J d m k i + lowLoss J d m k l)/2 := by
  let w := L.eqm T
  have hr := L.cut_low hd ht htd (localLine o j t) (electrons o t) i l
  have hz : L.avg w (anti (localLine o j t i)ᵀ (electrons o t l)) = 0 := by
    rw [electrons,local_right _ _ _ _ (z_c o j l t),electrons_anti ho]
    split
    · rw [one_mul]; exact hm
    · rw [zero_mul,map_zero]
  dsimp only at hr
  rw [corr_eq,hz,zero_div,zero_add] at hr
  apply hr.trans
  have hx := L.one_leg hj hd (L.on_c w hj he t) (L.c_bound w ho t) (hl.1 t) l
  have hy := L.one_leg hj hd (L.on_spin w hj he j t) (L.line_bound w ho j t) (hl.2 j t) i
  have hv := mul_le_mul hy hx (mul_nonneg hd.le (len_pos _))
    ((mul_nonneg hd.le (len_pos _)).trans hy)
  have hm' := (hl.1 t).1
  have hk := (hl.2 j t).1
  have hp := mul_nonneg (show 0 ≤ (d+m)*(d/2+k) by positivity)
    (sq_nonneg (len ((freeR J d).col i) - len ((freeR J d).col l)))
  simp only [lowLoss,Nat.cast_ofNat,qSq_len]
  unfold w at hv
  linarith only [hv,hp]

end Levels

end Kondo
