module

public import Kondo.ModeDegree

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Readout

variable {V : Type} [Fintype V] {J K U : V → V → ℝ} {η f g v w e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ}

theorem bound_load (hk : ∀ i j, K i j = K j i) (hw : State ω)
    (hz : ∀ i j, 0 ≤ current K η ω i j) (hp : ∀ i, η i*η i = 1)
    {c : ℝ} (hr : ∀ i, degree (current K η ω) i = c) (hv : ∑ i, v i*v i = 1) :
    load K η ω v ≤ 4*c := by
  let R := links (current K η ω)
  have hs (i j : V) : R i j = R j i := by
    simp only [R,links,current_symm hk hw η i j,eq_comm (a := i)]
  have hq : ∑ i, ∑ j, R i j * (v i*v i) = c := by
    simp only [← Finset.sum_mul]
    change ∑ i, degree (current K η ω) i * (v i*v i) = c
    simp_rw [hr]
    rw [← Finset.mul_sum,hv,mul_one]
  have hq' : ∑ i, ∑ j, R i j * (v j*v j) = c := by
    rw [sum_comm,← hq]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  have h : load K η ω v ≤
      ∑ i, ∑ j, (2*(R i j * (v i*v i)) + 2*(R i j * (v j*v j))) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases he : i = j
    · subst j
      simp [R,links]
    · simp only [R,links,he,↓reduceIte]
      change current K η ω i j * (v i*η i-v j*η j)^2 ≤ _
      have hh : (v i*η i-v j*η j)^2 ≤ 2*(v i*v i)+2*(v j*v j) := by
        have h1 (k : V) : (v k*η k)^2 = v k*v k := by rw [mul_pow,sq (η k),hp,mul_one,sq]
        linarith only [sq_nonneg (v i*η i+v j*η j),h1 i,h1 j]
      linarith only [mul_le_mul_of_nonneg_left hh (hz i j)]
  simp only [sum_add_distrib,← Finset.mul_sum,hq,hq'] at h
  linarith only [h]

theorem Eigen.load_trace (h : Eigen K U e) (hk : ∀ i j, K i j = K j i)
    (hp : ∀ i, η i*η i = 1) (ω : Op V →ₗ[ℝ] ℝ) :
    ∑ k, load K η ω (U k) = 2*offMoment K η ω := by
  simp only [load,offMoment,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : i = j
  · simp [he]
  have ha (k : V) : (U k i*η i-U k j*η j)^2 =
      U k i*U k i + U k j*U k j - 2*(η i*η j)*(U k i*U k j) := by
    rw [sub_sq,mul_pow,mul_pow,sq (η i),sq (η j),hp,hp]
    ring
  simp only [ha,← Finset.mul_sum,sum_sub_distrib,sum_add_distrib,h.2.1,he,
    ↓reduceIte,hk i j]
  ring

end Readout

end Kondo
