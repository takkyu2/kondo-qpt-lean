module

public import Kondo.RepLoss

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Rep

open Kondo.Flow

open DOS Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J K R : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {ω : Op V →ₗ[ℝ] ℝ}
  {g u a b c d r s t T ℓ : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

theorem Region.cost_at (h : Region J g u ℓ) (hE : FreeModes J U e)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η) (hs : s ∈ Set.Icc 0 g) (i j : V) :
    let b := bandLoss U e (10/g) 0 (2*g)
    lossR J (g/20) (2*g) (2*g) i + s*Real.sqrt 2*b j*kernelNorm J (g/20) i +
        2*u*(∑ y, freeK J (g/20) y i * b y) ≤ 4/10^18*g := by
  intro b
  have hk (y : V) : 0 ≤ freeK J (g/20) y i := (cutoff_kernel hj hp h.mid.1).2.1 y i
  have ht : (∑ y, freeK J (g/20) y i * b y) ≤ g*ℓ*kernelNorm J (g/20) i := by
    rw [mul_comm,kernelNorm,Finset.sum_mul]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h.band hE hj hp y) (hk y)
  have hn : 0 ≤ kernelNorm J (g/20) i := sum_nonneg fun y _ => hk y
  have h0 := hs.1
  have hu := h.u0
  refine le_trans ?_ (h.budget hj hp hs i)
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*u by positivity),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.band hE hj hp j)
      (show 0 ≤ s*Real.sqrt 2 by positivity)) hn]

theorem Region.test (h : Region J g u ℓ) (hE : FreeModes J U e)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η) (ht : T ≤ g/40) :
    BandTest J g u T U e (g/20) (10/g) 0 (2*g) (2*g) (g*ℓ) (0.094*g) := by
  have hv := h.temp ht
  have hg := h.pos
  refine ⟨hE,h.mid.1,hv.1,zero_le_one.trans h.strip,hv.2,
    h.source U e ⟨hg.le,le_rfl⟩ (by positivity),h.band hE hj hp,fun i => ?_⟩
  unfold legBudget
  linarith only [h.budget hj hp ⟨hg.le,le_rfl⟩ i,mul_le_mul_of_nonneg_left (h.ker i) hg.le,hg]

end Rep

end Kondo
