module

public import Kondo.BarePair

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

theorem weight_prod (hr : 0 ≤ r) (k : ℕ) (hk : k ≤ n) :
    weight r k * weight r (n-k) ≤ weight r n := by
  rw [weight,weight,weight,div_mul_div_comm,← pow_add,Nat.add_sub_of_le hk]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have he : (k:ℝ) + (↑(n-k):ℝ) = n := by exact_mod_cast Nat.add_sub_of_le hk
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) (n-k))]

theorem free_term (ho : Function.Injective o)
    (hw : ∀ i, ∑ j, |J i j| ≤ z) (hz : 0 ≤ z)
    (j : V) (hm : 0 ≤ m) (h0 : ω (atSite j locZ) = 0)
    (h : ∀ t i l, |corrLeg ω o j t i l| ≤ m) (i : V) (n : ℕ) :
    |ω (term (kinetic o J) o i n * atSite j locZ)| ≤ m * (z/2)^n := by
  have hv (k : ℕ) (hk : k ∈ range (n+1)) :
      |ω (piece (kinetic o J) o i n k * atSite j locZ)| ≤ m * weight (z/2) n := by
    rw [piece,smul_mul_assoc,sub_mul,map_smul,map_sub,smul_eq_mul,abs_mul]
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      (free_pair ho hw hz j false hm h0 (h false) i n k)
      (free_pair ho hw hz j true hm h0 (h true) i n k))) (abs_nonneg _)).trans ?_
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (weight_prod (by positivity : 0 ≤ z/2) k
        (Nat.le_of_lt_succ (mem_range.mp hk))) hm)
  rw [term,Finset.sum_mul,map_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum hv).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,weight]
  push_cast
  field_simp

open Filter Topology

theorem test_series {f p : ℕ → ℝ} {x y : ℝ}
    (h : ∀ n, |f n| ≤ p n) (hf : HasSum f x) (hp : HasSum p y) : |x| ≤ y :=
  le_of_tendsto_of_tendsto' (continuous_abs.continuousAt.tendsto.comp hf) hp
    (fun _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => h n))

theorem free_tail (ho : Function.Injective o)
    (hw : ∀ i, ∑ j, |J i j| ≤ z) (hz : 0 ≤ z)
    (hl : LocalCost o (kinetic o J) r) (ha : 0 ≤ a) (hr : a*r < 1) (hx : a*(z/2) < 1)
    (j : V) (hm : 0 ≤ m) (h0 : ω (atSite j locZ) = 0)
    (h : ∀ t i l, |corrLeg ω o j t i l| ≤ m) (i : V) :
    |ω (remainder (kinetic o J) o a i * atSite j locZ)| ≤
      m * ((a*(z/2))^2/(1-a*(z/2))) := by
  let F : Op V →ₗ[ℝ] ℝ := ω.comp (LinearMap.mulRight ℝ (atSite j locZ))
  have ht := (remainder_sum hl ho ha hr i).map F F.continuous_of_finiteDimensional
  have hs : HasSum (fun n : ℕ => m*(a*(z/2))^(n+2)) (m*((a*(z/2))^2/(1-a*(z/2)))) := by
    rw [div_eq_inv_mul ((a*(z/2))^2) (1-a*(z/2))]
    simp only [pow_add]
    exact ((hasSum_geometric_of_lt_one (by positivity) hx).mul_right _).mul_left _
  refine test_series ?_ ht hs
  intro n
  change |ω ((a^(n+2) • term (kinetic o J) o i (n+2)) * atSite j locZ)| ≤ _
  rw [smul_mul_assoc,map_smul,smul_eq_mul,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ a^(n+2)),mul_pow]
  exact (mul_le_mul_of_nonneg_left (free_term ho hw hz j hm h0 h i (n+2))
    (by positivity : 0 ≤ a^(n+2))).trans_eq (by ring)

end Slab

end Kondo
