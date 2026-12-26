module

public import Kondo.RepCost
public import Kondo.InterpDirect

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

theorem Region.slope (h : Region J g u ℓ) (hE : FreeModes J U e)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hs : s ∈ Set.Icc 0 g) (ht : 0 < T) (htg : T ≤ g/40)
    (hB : Extra o η B (0.001*g)) :
    let K := freeK J (g/20)
    let ω := gibbs (H o J s u + B) T false
    |ω (total V exchange) - 2*s*ω (rkky K η)| ≤ 3*((Fintype.card V:ℝ)*(4/10^18*g)) := by
  have ha : (H o J s u + B)ᵀ = H o J s u + B := by rw [transpose_add,H_trans _ _ _ _ hj,hB.sym]
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  have hb := h.temp htg
  have hc := Interpolate.direct L hB ho hj hp hs.1 h.u0 (zero_le_one.trans h.strip) h.mid.1 hE
    (h.source U e hs le_rfl) ht.le hb.1 hb.2
  dsimp only
  rw [L.grand_eq ht]
  refine (L.slope_bound T (hB.plus _ _ _) hc hs.1 hp _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [slopeLoss,moveCost,Nat.cast_ofNat,sub_self,abs_zero,sum_const_zero,mul_zero,add_zero]
  refine (sum_le_sum fun i _ => h.cost_at hE hj hp hs i i).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

end Rep

end Kondo
