module

public import Kondo.Tangent

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B C F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}


theorem norm_div_sum {p : V → ℝ} (S : Finset V) (hh : 0 ≤ t)
    (he : ∑ i ∈ S, p i ≤ t * vacNorm A^2) :
    ∑ i ∈ S, p i/vacNorm A^2 ≤ t := by
  rw [← Finset.sum_div]
  rcases (vnorm_nn A).eq_or_lt with h | h
  · simpa [← h] using hh
  exact (div_le_iff₀ (by positivity)).mpr he

omit [Fintype V] in
theorem fan_linear (S : Finset V) (p : V → ℝ) (h : (S.card : ℝ) ≤ d.z)
    (hc : 0 ≤ c) (hs : d.ell ≤ a+c)
    (hb : d.z * (a+c-d.ell) + t*c ≤ d.z*d.beta)
    (he : ∑ i ∈ S, p i ≤ S.card + t) :
    ∑ i ∈ S, (a-d.ell+c*p i) ≤ d.z*d.beta := by
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum]
  linarith only [hb,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_left he hc]

theorem fan_excess (v : d.Valid) (S : Finset V) (hn : i ∉ S)
    (hz : (S.card:ℝ) ≤ d.z) (ha : block I * A = A) :
    ∑ j ∈ S, excess d i j I A ≤ d.z * d.beta := by
  by_cases hi : I i = 1
  · let U := S.filter fun j => I j = 1
    have hs : U ⊆ S := filter_subset _ _
    have he := trip_many U (notMem_mono hs hn)
      (fun j hj => kept_T ha (mem_filter.mp hj).2)
    have hc : 0 ≤ d.coeffT := by
      unfold Tariff.coeffT Tariff.costT
      have := v.hy
      positivity
    have hu : (U.card:ℝ) ≤ d.z := (Nat.cast_le.mpr (card_le_card hs)).trans hz
    have hq := norm_div_sum U (by positivity) he
    have hl := fan_linear U _ hu hc v.lowT v.highT hq
    simpa only [U,Finset.sum_filter,excess,hi,true_and,eq_self,
      show (1:Tag) ≠ 2 from by decide,false_and,↓reduceIte] using hl
  by_cases hq : I i = 2
  · let U := S.filter fun j => I j = 2
    have hs : U ⊆ S := filter_subset _ _
    have he := eta_many U (notMem_mono hs hn)
      (fun j hj => kept_Q ha (mem_filter.mp hj).2)
    have hc : 0 ≤ d.coeffQ := by
      unfold Tariff.coeffQ
      have := v.base_nn
      have := v.ht
      positivity
    have hu : (U.card:ℝ) ≤ d.z := (Nat.cast_le.mpr (card_le_card hs)).trans hz
    have hf := norm_div_sum U (by positivity) he
    have hl := fan_linear (t := 1) U _ hu hc v.lowQ (by simpa using v.highQ) hf
    simpa only [U,Finset.sum_filter,excess,hq,true_and,eq_self,
      show (2:Tag) ≠ 1 from by decide,false_and,↓reduceIte] using hl
  simpa [excess,hi,hq] using mul_nonneg v.z_pos.le v.hb

def fanPay (d : Tariff) (C : Table V) (i j : V) :=
  ∑ I ∈ hits j (hits i univ), units (I i)*(d.ell+excess d i j I (C I * block 0))*amount d.w C I

theorem fan_decomp (d : Tariff) (C : Table V) (i j : V) :
    fanPay d C i j = d.ell*shared d.w C i j +
      ∑ I, units (I i)*amount d.w C I*excess d i j I (C I * block 0) := by
  rw [fanPay,shared,Finset.mul_sum]
  simp only [hits,Finset.sum_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro I _
  by_cases hi : I i = 0
  · simp [hi,units,fee]
  by_cases hj : I j = 0
  · simp [hj,excess]
  simp [hi,hj]
  ring

theorem fan_sum (v : d.Valid) (S : Finset V) (hn : i ∉ S)
    (hz : (S.card:ℝ) = d.z) (C : Table V) (hc : Cluster o C)
    (hr : incident d.w C i ≤ d.r)
    (hk : ∀ j ∈ S, shared d.w C i j = a) :
    ∑ j ∈ S, fanPay d C i j ≤ d.z*(a*d.ell+d.r*d.beta) := by
  simp only [fan_decomp,sum_add_distrib]
  rw [sum_congr rfl (g := fun _ => d.ell*a) (fun j hj => by rw [hk j hj]),
    sum_const,nsmul_eq_mul,hz,Finset.sum_comm (s := S)]
  have he : ∑ I, ∑ j ∈ S, units (I i)*amount d.w C I*excess d i j I (C I * block 0) ≤
      incident d.w C i * (d.z*d.beta) := by
    rw [incident,Finset.sum_mul]
    apply sum_le_sum
    intro I _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (fan_excess v S hn hz.le (hc.pure I).on_vac)
      (mul_nonneg (units_nn _) (amount_nn (v.factor _) _ _))
  linarith only [he,mul_le_mul_of_nonneg_right hr (mul_nonneg v.z_pos.le v.hb)]

end Kondo
