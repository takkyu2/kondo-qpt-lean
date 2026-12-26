module

public import Kondo.ShoalPairs
public import Kondo.ShoalStochastic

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

variable {s : V → Bool}

theorem rotate (f : V → V → V → ℝ) :
    (∑ i, ∑ j, ∑ k, f k i j) = ∑ i, ∑ j, ∑ k, f i j k := by
  have hh (i : V) : (∑ j, ∑ k, f k i j) = ∑ k, ∑ j, f k i j := sum_comm
  simp_rw [hh]
  exact sum_comm

theorem third (ht : ∀ i, ∑ j, B i j = 1) (hd : ∀ i, B i i = 0)
    (hn : ∀ i j, 0 ≤ B i j) (hs : ∀ i j, B i j = B j i)
    (hu : ∀ i j, s i = s j → B i j ≤ 0.01343)
    (hp : ∀ i, 0.1002 ≤ ∑ j, like B s i j) (hl : ∀ i, 0.071 ≤ ∑ j, unlike B s i j ^ 2) :
    ∑ i, (B*B*B) i i ≤ 0.03*Fintype.card V := by
  have ht' (i : V) : (B*B*B) i i = ∑ j, ∑ k, B i j * B i k * B j k := by
    simp only [Matrix.mul_apply,Finset.sum_mul]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [hs j i,hs k j]
    ring
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    sum_le_sum (s := univ) fun k _ => triangle (by norm_num) hd hn hs hu i j k
  simp_rw [ht']
  apply hh.trans
  have hx := sum_le_sum (s := univ) fun i _ => pair_bound ht hn hp hl i
  simp only [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,sum_add_distrib] at hx ⊢
  have hy : (∑ i, ∑ j, ∑ k, distinctPair B s j i k) =
      ∑ i, ∑ j, ∑ k, distinctPair B s i j k := sum_comm
  rw [hy,rotate (distinctPair B s)]
  linarith only [hx]

theorem cube_trace (he : Eigen K U e) (hD : 0 < D) (hk : ∀ i, degree K i = D) :
    ∑ k, val (e k) D ^ 3 = ∑ i, (step K D * step K D * step K D) i i := by
  apply spectral_sum he
  intro k
  simp only [← mulVec_mulVec,action he hD hk,mulVec_smul,smul_smul]
  congr 1
  ring

end Shoal

end Kondo
