module

public import Kondo.FreeMix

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

def testing (ω : Op V →ₗ[ℝ] ℝ) (j : V) (n : ℕ) : Op V →ₗ[ℝ] Op V →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y => ω (pair n X Y * atSite j locZ)
      map_add' := by
        intro Y Z
        simp only [pair,transpose_add,mul_add,smul_add,
          add_mul,sub_mul,map_add,map_sub]
        abel
      map_smul' := by
        intro t Y
        simp only [pair,transpose_smul,mul_smul_comm,RingHom.id_apply,
          smul_comm ((-1:ℝ)^n) t,← smul_sub,smul_mul_assoc,map_smul] }
  map_add' := by
    intro X Y
    ext Z
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,pair,transpose_add,
      add_mul,smul_add,sub_mul,map_add,map_sub]
    abel
  map_smul' := by
    intro t X
    ext Z
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,RingHom.id_apply,pair,
      transpose_smul,smul_mul_assoc,smul_comm ((-1:ℝ)^n) t,← smul_sub,map_smul]

variable {ω : Op V →ₗ[ℝ] ℝ} {m : ℝ}

theorem test_zero (ho : Function.Injective o) (j : V) (t : Bool) (n : ℕ)
    (hz : ω (atSite j locZ) = 0)
    (h : ∀ i l, |corrLeg ω o j t i l| ≤ m) (i l : V) :
    |testing ω j n (c o i t) (c o l t)| ≤ 2*m := by
  have hr : ω (c o i t * (c o l t)ᵀ * atSite j locZ) = -corrLeg ω o j t l i := by
    apply eq_neg_of_add_eq_zero_left
    rw [corrLeg,← map_add,← add_mul,car_mixed o ho]
    split
    · rw [one_mul,hz]
    · rw [zero_mul,map_zero]
  change |ω (pair _ _ _ * _)| ≤ _
  rw [pair,sub_mul,smul_mul_assoc,map_sub,map_smul,smul_eq_mul,hr]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_neg,two_mul]
  exact add_le_add (h _ _) (h _ _)

theorem free_pair (ho : Function.Injective o)
    (hw : ∀ i, ∑ j, |J i j| ≤ z) (hz : 0 ≤ z)
    (j : V) (t : Bool) (hm : 0 ≤ m) (h0 : ω (atSite j locZ) = 0)
    (h : ∀ i l, |corrLeg ω o j t i l| ≤ m) (i : V) (n k : ℕ) :
    |ω (pairAt (kinetic o J) o i t n k * atSite j locZ)| ≤
      2*m*weight (z/2) k*weight (z/2) (n-k) := by
  let F := testing ω j n
  have ht (l : V) := free_leg ho hw hz (F.flip (c o l t)) t (by positivity : 0 ≤ 2*m)
    (fun v => test_zero ho j t n h0 h v l) i k
  have hn : 0 ≤ weight (z/2) k := by unfold weight; positivity
  exact (free_leg ho hw hz (F (leg (kinetic o J) o i t k)) t
    (by positivity : 0 ≤ weight (z/2) k * (2*m)) ht i (n-k)).trans_eq (by ring)

end Slab

end Kondo
