module

public import Kondo.InterpDirect
public import Kondo.RatePoly

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Interpolate

open Thermo Kondo.Path Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K R : V → V → ℝ} {η : V → ℝ}
  {A B D X Y : Op V} {ω : Op V →ₗ[ℝ] ℝ}
  {g u a b c d r s t T ℓ : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

theorem slope (h : DOS.WeakBox J g ℓ) (hE : FreeModes J U e)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hs : s ∈ Set.Icc 0 g) (ht : 0 < T) (htg : T ≤ g/40)
    (hB : Extra o η B (0.001*g)) :
    let K := freeK J (g/20)
    let ω := gibbs (H o J s 0 + B) T false
    |ω (total V exchange) - 2*s*ω (rkky K η)| ≤ 3*((Fintype.card V:ℝ)*DOS.err g ℓ s) := by
  have ha : (H o J s 0 + B)ᵀ = H o J s 0 + B := by rw [transpose_add,H_trans _ _ _ _ hj,hB.sym]
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  have hg := h.pos
  have hb : 2*(10/g)*T ≤ 1 := by
    field_simp
    linarith only [htg,hg]
  have hc := direct L hB ho hj hp hs.1 le_rfl (by positivity) h.mid.1 hE
    (h.source hE hj hp hs le_rfl) ht.le (by linarith only [htg]) hb
  dsimp only
  rw [L.grand_eq ht]
  refine (L.slope_bound T (hB.plus _ _ _) hc hs.1 hp _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (sum_le_sum fun i _ => h.slope hE hj hp hs.1 i ((h.matching hj hp).2 i)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

end Interpolate

end Kondo
