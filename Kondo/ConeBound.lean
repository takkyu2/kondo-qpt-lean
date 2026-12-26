module

public import Kondo.ConeSeries
public import Kondo.ConeBill

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

theorem anti_limit {P Q : ℕ → Op V} (hP : HasSum P X) (hQ : HasSum Q Y)
    {w : ℕ × ℕ → ℝ} (hs : Summable w) (h : ∀ p, 0 ≤ w p)
    (hc : ∀ m n, Cap (anti (P m) (Q n)) (w (m,n))) : Cap (anti X Y) (∑' p, w p) := by
  have hf (s : Finset ℕ) : Cap (anti (∑ m ∈ s, P m) (∑ n ∈ s, Q n)) (∑' p, w p) := by
    have he : anti (∑ m ∈ s, P m) (∑ n ∈ s, Q n) =
        ∑ p ∈ s ×ˢ s, anti (P p.1) (Q p.2) := by
      rw [anti,sum_product]
      simp only [anti,Finset.sum_mul,Finset.mul_sum,sum_add_distrib]
      rw [sum_comm (f := fun n m => P m * Q n)]
    rw [he]
    exact (Cap.sum (s ×ˢ s) (X := fun p => anti (P p.1) (Q p.2)) (k := w)
        (fun p _ => hc p.1 p.2)).mono (hs.sum_le_tsum _ (fun p _ => h p))
  refine ⟨tsum_nonneg h, fun v => ?_⟩
  have hd : Continuous (fun M : Op V => size (M *ᵥ v)) := by
    simp only [size,mulVec,dotProduct]
    fun_prop
  exact le_of_tendsto_of_tendsto' (hd.continuousAt.tendsto.comp
    ((Tendsto.mul hP hQ).add (Tendsto.mul hQ hP))) tendsto_const_nhds (fun s => (hf s).2 v)

theorem ray_bound (L : Levels A) (h : LocalCost o A r) (ho : Function.Injective o)
    (i : Label V) (ht : |t| *(2*r) ≤ 1/39) :
    Cap (Slab.motion A (leg o i) t) (21/20) := by
  have he := ray_sum L h ho i ht (by norm_num)
  exact (Cap.series (fun n => ray_cap h ho i n ht) he
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num))).mono (by norm_num)

end Pulse

end Kondo
