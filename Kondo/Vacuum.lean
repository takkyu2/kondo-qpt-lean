module

public import Kondo.Energy

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V]

theorem expect_apply (v : Config V → ℝ) (A : Op V) :
    expect v A = (v ⬝ᵥ A *ᵥ v) / (v ⬝ᵥ v) := rfl

theorem expect_state {v : Config V → ℝ} (h : v ≠ 0) : State (expect v) := by
  have hn : v ⬝ᵥ v ≠ 0 := mt dotProduct_self_eq_zero.mp h
  refine ⟨?_, ?_, ?_⟩
  · rw [expect_apply, one_mulVec, div_self hn]
  · intro A
    rw [expect_apply, expect_apply, dotProduct_transpose_mulVec]
  · intro A
    rw [expect_apply, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem expect_half {v : Config V → ℝ} (h : v ≠ 0) (hq : totalQ V *ᵥ v = 0) :
    Half (expect v) := by
  refine ⟨expect_state h, ?_⟩
  rw [expect_apply, ← mulVec_mulVec, hq, mulVec_zero, dotProduct_zero, zero_div]

def localVac (a : Orb) : ℝ := if a = 0 then 1 else if a = 1 then -1 else 0

def vacuum (V : Type) [Fintype V] (x : Config V) : ℝ := ∏ i, localVac (x i)

theorem vacuum_ne (V : Type) [Fintype V] : vacuum V ≠ 0 := by
  intro h
  have e := congrFun h (fun _ => 0)
  simp [vacuum, localVac] at e

theorem localVac_P : singlet *ᵥ localVac = localVac := by
  ext a
  fin_cases a <;>
    norm_num [singlet, add_mulVec, sub_mulVec, smul_mulVec, E, Matrix.single_mulVec_eq,
      localVac, Pi.single_apply]

theorem localVac_charge : charge *ᵥ localVac = 0 := by
  simp [charge, add_mulVec, sub_mulVec, E, Matrix.single_mulVec_eq, localVac]

theorem act_prod (i : V) (A : Atom) (x : Config V) :
    (atSite i A *ᵥ vacuum V) x =
      (A *ᵥ localVac) (x i) * ∏ j ∈ univ.erase i, localVac (x j) := by
  rw [act]
  change _ = (∑ b, A (x i) b * localVac b) * _
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro b _
  unfold vacuum
  rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self, mul_assoc]
  congr 2
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem vac_P (i : V) : P i *ᵥ vacuum V = vacuum V := by
  ext x
  rw [P, act_prod, localVac_P, mul_prod_erase univ (fun j => localVac (x j)) (mem_univ i)]
  rfl

theorem vac_C (i : V) : atSite i charge *ᵥ vacuum V = 0 := by
  ext x
  rw [act_prod, localVac_charge]
  simp

theorem vac_Q (i : V) : Q i *ᵥ vacuum V = 0 := by
  rw [Q, lift_mul, ← mulVec_mulVec, vac_C, mulVec_zero]

theorem vac_T (i : V) : T i *ᵥ vacuum V = 0 := by
  rw [T, sub_mulVec, sub_mulVec, one_mulVec, vac_P, vac_Q, sub_self, sub_zero]

theorem vac_half (V : Type) [Fintype V] : Half (expect (vacuum V)) := by
  apply expect_half (vacuum_ne V)
  simp [totalQ, Matrix.sum_mulVec, vac_C]

theorem vac_star (o : V → ℕ) (J : V → V → ℝ) (ho : Function.Injective o)
    {i : V} (h : J i i = 0) : expect (vacuum V) (starHop o J i) = 0 := by
  rw [star_split o J ho h (vac_half V).1]
  simp [expect_apply, ← mulVec_mulVec, vac_Q]

theorem vac_energy (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (ho : Function.Injective o)
    (h : ∀ i, J i i = 0) (hs : ∀ i j, J i j = J j i) :
    expect (vacuum V) (H o J g u) = -(Fintype.card V : ℝ) * (3*g/4) := by
  have tt (i : V) : expect (vacuum V) (T i) = 0 := by simp [expect_apply, vac_T]
  have qq (i : V) : expect (vacuum V) (Q i) = 0 := by simp [expect_apply, vac_Q]
  simp [H, kinetic_eq o J ho h hs, vac_star o J ho (h _), onsite, tt, qq, (vac_half V).1.1]
  ring

end Kondo
