module

public import Kondo.ShoalTrace
public import Kondo.ShoalLoad

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Shoal

open Real DOS Readout Diffusion Trinomial

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {T B : Matrix V V ℝ}
  {e τ f η : V → ℝ} {ω : Op V →ₗ[ℝ] ℝ} {b c a h d D C L' : ℝ}
  {L n m : ℕ}

omit [Fintype V] in
theorem pos (hk : ∀ i j, 0 ≤ K i j) (hD : 0 < D) (i j : V) :
    0 ≤ step K D i j := by
  simp only [step,Matrix.of_apply,links]
  split
  · simp
  exact div_nonneg (hk i j) hD.le

omit [Fintype V] in
theorem flip (hs : ∀ i j, K i j = K j i) (D : ℝ) (i j : V) :
    step K D i j = step K D j i := by
  simp only [step,Matrix.of_apply,links,eq_comm (a := i),hs i j]

theorem row (hr : ∀ i, degree K i = D) (hD : 0 < D) (i : V) :
    ∑ j, step K D i j = 1 := by
  simp only [step,Matrix.of_apply,← Finset.sum_div]
  rw [← degree,hr,div_self hD.ne']

theorem range_bound (he : Eigen K U e) (hD : 0 < D) (hk : ∀ i, degree K i = D)
    (hn : ∀ i j, 0 ≤ K i j) (k : V) : |val (e k) D| ≤ 1 := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => |U k i|) ⟨k,mem_univ _⟩
  have ht : 0 < |U k i| := by
    by_contra! h
    have h0 (j : V) : U k j = 0 := abs_nonpos_iff.mp ((hi j (mem_univ _)).trans h)
    have hh := he.1 k k
    simp [h0] at hh
  have hx := congrFun (action he hD hk k) i
  apply le_of_mul_le_mul_right _ ht
  rw [one_mul,← abs_mul,← show (∑ j, step K D i j * U k j) = val (e k) D * U k i from hx]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, step K D i j * |U k i| := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_of_nonneg (pos hn hD i j)]
      exact mul_le_mul_of_nonneg_left (hi j (mem_univ _)) (pos hn hD i j)
    _ = _ := by rw [← Finset.sum_mul,row hk hD,one_mul]

theorem weighted_val (he : Eigen K U e) (hD : 0 < D) (hk : ∀ i, degree K i = D)
    (hn : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hp : ∀ i, η i*η i = 1) (hz : ∀ i j, 0 ≤ K i j*(η i*η j*zz ω i j))
    (hu : ∀ i j, links K i j ≤ b*D) :
    (∑ k, val (e k) D * Readout.load K η ω (U k)) ≤ 2*b*offMoment K η ω := by
  have h0 (i : V) : step K D i i ≤ 0 := by simp [step,links]
  have hb (i j : V) : -(η i*η j)*step K D i j ≤ b := by
    have ht : -(η i*η j) ≤ 1 := by
      nlinarith only [hp i,hp j,sq_nonneg (η i + η j)]
    exact (mul_le_of_le_one_left (pos hn hD i j) ht).trans ((div_le_iff₀ hD).mpr (hu i j))
  simpa only [zero_add] using weighted he (action he hD hk) hp hs hz h0 hb

end Shoal

end Kondo
