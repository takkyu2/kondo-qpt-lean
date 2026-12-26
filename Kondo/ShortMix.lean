module

public import Kondo.BareCost

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

namespace Slab

variable {r q z : ℝ} {s n : ℕ} {X : Op V} {S : Finset V}

variable {ω : Op V →ₗ[ℝ] ℝ} {m : ℝ}

def mixFee (a r z g u m : ℝ) :=
  tailFee a r g u/2 + m*((a*(z/2))^2/(1-a*(z/2)))

theorem mix_rem (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) (hz : 0 ≤ z) (hw : ∀ i, ∑ j, |J i j| ≤ z)
    (hg : 0 < g) (hu : 0 ≤ u) (hb : 2*z + (3*g/4+u/2) ≤ r)
    (ha : 0 ≤ a) (hl : a*r < 1) (hs : State ω) (j : V) (hm : 0 ≤ m)
    (h0 : ω (atSite j locZ) = 0) (h : ∀ t i l, |corrLeg ω o j t i l| ≤ m) (i : V) :
    |ω (remainder (H o J g u) o a i * atSite j locZ)| ≤ mixFee a r z g u m := by
  have hx := (((perturb ho hj hd hz hw hg.le hu hb (by linarith) ha hl i).mul
    (cap_z j)).mean hs)
  have hc := (LocalCost.hopping ho hj hd hz hw).mono (show 2*z ≤ r by linarith)
  have ht := free_tail ho hw hz hc ha hl
    ((mul_le_mul_of_nonneg_left (by linarith : z/2 ≤ r) ha).trans_lt hl) j hm h0 h i
  rw [sub_mul,map_sub,← div_eq_mul_one_div] at hx
  have hv := (abs_add_le _ _).trans (add_le_add hx ht)
  rw [sub_add_cancel] at hv
  exact hv

theorem mixed_slope (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) (hz : 0 ≤ z) (hw : ∀ i, ∑ j, |J i j| ≤ z)
    (hg : 0 < g) (hu : 0 ≤ u) (hb : 2*z + (3*g/4+u/2) ≤ r)
    (ha : 0 ≤ a) (hl : a*r < 1) (hs : State ω) (j : V) (hm : 0 ≤ m)
    (h0 : ω (atSite j locZ) = 0) (h : ∀ t i l, |corrLeg ω o j t i l| ≤ m) (i : V) :
    |ω (slab (H o J g u) o a i * atSite j locZ) -
      ((1-a*u/4)*crossed ω i j + (a*g/8)*zz ω i j)| ≤ mixFee a r z g u m := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u hj)
  have hh := mix_rem ho hj hd hz hw hg hu hb ha hl hs j hm h0 h i
  rw [remainder,term_zero ho,term_one ho hj,sub_mul,add_mul,smul_mul_assoc,sub_mul,
    smul_mul_assoc,smul_mul_assoc,map_sub,map_add,map_smul,map_sub,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at hh
  rw [slab_eq L (bare ho hj hd hz hw hg.le hu hb) ho ha hl,crossed,zz]
  refine le_trans (le_of_eq ?_) hh
  congr 1
  ring

end Slab

end Kondo
