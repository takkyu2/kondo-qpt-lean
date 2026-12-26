module

public import Kondo.BitNorm
public import Kondo.AbsMin
public import Kondo.FinLaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse



variable {V : Type} [Fintype V] {A : Op V} {η : V → ℝ} {ω : Op V →ₗ[ℝ] ℝ}

theorem bottom_column (L : Levels A) (h : FiniteLaw A η) (hw : Ground A ω) :
    ∃ i, L.e i = minEnergy A ∧ ∀ M, ω M = L.rep M i i := by
  obtain ⟨i,hi⟩ := L.at_bottom
  have h0 : L.e i = minEnergy A := by rwa [L.eq_min,L.avg_energy]
  have he := expect_state (unit_nonzero (L.sample_one i))
  have hm : expect (L.U.col i) A = minEnergy A := by
    rw [← L.sample,L.rep_self,diagonal_apply_eq,h0]
  have hh := (h.2 ω hw).1 _ he
  have hω := hh.2 (le_antisymm (hm.trans_le (minEnergy_le A hw.1.1)) hh.1)
  exact ⟨i,h0,fun M => by rw [L.sample,hω]⟩

def column (L : Levels A) (i : Config V) : Op V →ₗ[ℝ] ℝ where
  toFun X := L.rep X i i
  map_add' := by simp
  map_smul' := by simp

theorem col_prod (L : Levels A) (i : Config V) (X Y : Op V) :
    column L i (Xᵀ * Y) = ∑ j, L.rep X j i * L.rep Y j i := by
  simp only [column,LinearMap.coe_mk,AddHom.coe_mk,L.rep_mul,L.rep_trans,Matrix.mul_apply,
    transpose_apply]

theorem col_bound (L : Levels A) (i : Config V) {X : Op V} {z : ℝ}
    (h : ∀ ω, State ω → |ω X| ≤ z) (N : Op V) :
    column L i (Nᵀ * X * N) ≤ z * column L i (Nᵀ * N) := by
  let v := L.U.col i
  have hf (M : Op V) : column L i (Nᵀ*M*N) = (N *ᵥ v) ⬝ᵥ M *ᵥ (N *ᵥ v) := by
    change L.rep _ i i = _
    rw [L.sample,expect_apply,L.sample_one,div_one,← mulVec_mulVec,← mulVec_mulVec,
      Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,transpose_transpose]
  rw [hf,← Matrix.mul_one Nᵀ,hf,one_mulVec]
  by_cases hv : N *ᵥ v = 0
  · simp [hv]
  exact (div_le_iff₀ (self_pos hv)).mp (le_trans (le_abs_self _) (h _ (expect_state hv)))

end Pulse

end Kondo
