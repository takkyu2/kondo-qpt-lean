module

public import Kondo.CapState
public import Kondo.NestDiff

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Hot

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X Y B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m n : ℕ}
  {S R : Finset V} {i j : V}

def bias (η : V → ℝ) (h : ℝ) := (-h) • M η

theorem cost_bias (ho : Function.Injective o) (he : ∀ i, η i * η i = 1)
    (hh : 0 ≤ h) : LocalCost o (bias η h) h := by
  refine ⟨hh,fun S X a hx hc F b hb hf => ?_⟩
  have hz (i : V) : Inside o {i} (atSite i locZ) :=
    Inside.site ho z_even (mem_singleton_self i)
  have hm : comm (M η) X = ∑ i ∈ S, η i • comm (atSite i locZ) X := by
    simp only [M,comm_sum,comm_smul]
    symm
    apply sum_subset (subset_univ S)
    intro i _ hi
    rw [hx.vanish (hz i) (disjoint_singleton_right.mpr hi),smul_zero]
  rw [bias,comm_smul,hm,map_smul,map_sum]
  have hl (i : V) (hi : i ∈ S) :
      Cap (F (η i • comm (atSite i locZ) X)) (b*(2*1*a)) := by
    have hv : Confined o S (atSite i locZ) := Confined.put (even_graded z_even) hi
    have hy : Confined o S (comm (atSite i locZ) X) := by
      simpa only [union_idempotent] using hv.bracket hx
    have ht := hf S _ _ (by omega) hy (((cap_z i).mono (by norm_num : (1:ℝ)/2 ≤ 1)).commutator hc)
    have hs : |η i| = 1 := by
      nlinarith [he i,sq_abs (η i),abs_nonneg (η i)]
    rw [map_smul]
    exact (ht.scale (η i)).mono (by rw [hs,one_mul])
  refine ((Cap.sum S hl).scale _).mono ?_
  rw [abs_neg,abs_of_nonneg hh,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Hot

end Kondo
