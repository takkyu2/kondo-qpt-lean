module

public import Kondo.OffCut

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {g u d s m k b T : ℝ} {A : Op V} {ω : Op V →ₗ[ℝ] ℝ}

open Kondo.Flow

def legBudget (J : V → V → ℝ) (g u d m k R : ℝ) (i : V) :=
  lossR J d m k i + (g/4+2*u*R+g*Real.sqrt 2*R) * kernelNorm J d i

theorem fixed_bound (hw : State ω) (j y : V) (t : Bool)
    (hz : ω (atSite j locZ) = 0) (hg : 0 ≤ g) (hu : 0 ≤ u)
    (hh : |occupationSpin ω y j (!t)| ≤ b) :
    |fixedPart ω g u j t y| ≤ g/8 + u*b := by
  have ht : |signBit t| = 1 := by cases t <;> simp
  rw [fixedPart,diagForce,lift_add,lift_smul,lift_smul,nBar,lift_sub,lift_smul,lift_one,
    add_mul,smul_mul_assoc,smul_mul_assoc,sub_mul,smul_mul_assoc,one_mul,map_add,
    map_smul,map_smul,map_sub,map_smul,hz,smul_zero,sub_zero,smul_eq_mul,smul_eq_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_div,abs_mul,ht,abs_of_nonneg hg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left (hw.zz_abs y j) (by positivity : 0 ≤ 1*g/2)).trans_eq
      (by ring)
  rw [abs_mul,abs_of_nonneg hu]
  exact mul_le_mul_of_nonneg_left hh hu

namespace Levels

variable (L : Levels A) (E : Levels (oneBody J)) {R : ℝ}

theorem off_budget (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hd : 0 < d) (ht : 0 ≤ T) (htd : T ≤ d/2)
    (he : Eom A o J g u) (hs : total V plus * A = A * total V plus)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (hb : 0 ≤ b) (hbt : 2*b*T ≤ 1) (ρ : ℝ)
    (hl : LineBound L (L.eqm T) o g u m k) (hr : ∀ i, legLoss E b ρ m i ≤ R)
    (i l j : V) (t : Bool) :
    |corrLeg (L.equilibrium T) o j t i l| ≤
      (legBudget J g u d m k R i + legBudget J g u d m k R l)/2 := by
  have hm := L.mean_z T hs j
  have hf (y : V) := fixed_bound (L.state T) j y t hm hg hu
    ((L.quiet_leg E (quiet_z o j (!t)) hm ho hj he ht hb hbt ρ y (hl.1 (!t))).trans (hr y))
  have hn := (legLoss_nn E hb (hl.1 t).1 ρ j).trans (hr j)
  have ha := L.tails_off (L.eqm T) ho hj hd he i l j t hm hl (by positivity : 0 ≤ g/8+u*R) hf
  have hx := L.off_cut ho hj hd ht htd he i l j t hm hl
  have hk : 0 ≤ kernelNorm J d i + kernelNorm J d l :=
    add_nonneg (sum_nonneg fun _ _ => (cutoff_kernel hj hp hd).2.1 _ _)
      (sum_nonneg fun _ _ => (cutoff_kernel hj hp hd).2.1 _ _)
  have h1 := (L.patch_half E ho hj he hg ht hb hbt ρ j t (hl.1 _)).trans
    (mul_le_mul_of_nonneg_left (hr j) (by positivity))
  have h2 := mul_le_mul_of_nonneg_right h1 hk
  have hv := (abs_add_le _ _).trans (add_le_add hx ha)
  rw [sub_add_cancel] at hv
  refine hv.trans ?_
  unfold legBudget lossR equilibrium at *
  linarith only [h2]

end Levels

end Kondo
