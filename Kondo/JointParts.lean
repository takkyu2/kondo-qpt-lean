module

public import Kondo.JointGap
public import Kondo.JointBlock

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Joint

open Real

variable {V : Type} [Fintype V] [DecidableEq V] {A B X Z : Matrix V V ℝ}
  {a b x v : V → ℝ} {c t r : ℝ} {i j : V}

theorem column (L : Levels B) {D : Matrix V V ℝ} (M : Levels D) (j : V) :
    ∃ i, (L.Uᵀ*M.U) i j ≠ 0 := by
  let Y := L.Uᵀ*M.U
  have hh : Yᵀ*Y = 1 := by
    simp only [Y,transpose_mul,transpose_transpose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc L.U L.Uᵀ,L.right,one_mul,M.left]
  by_contra! hn
  have h : (Yᵀ*Y) j j = 0 := by simp [Y,Matrix.mul_apply,hn]
  simp [hh] at h

theorem one_block (h : Commute B A) (L : Levels B) (M : Levels (A+t • B))
    (hr : ∀ i, ∑ j, |L.rep A i j| ≤ r) (hg : ∀ i j, L.e i ≠ L.e j → 2*r < |t*(L.e i-L.e j)|)
    (k : V) : ∃ y, ∀ i, L.e i*(L.Uᵀ*M.U) i k = (L.Uᵀ*M.U) i k * y := by
  obtain ⟨j,hj⟩ := column L M k
  have hb (i : V) (hi : (L.Uᵀ*M.U) i k ≠ 0) : |M.e k-t*L.e i| ≤ r :=
    inner_band (v := (L.Uᵀ*M.U).col k) (i := i) (same h L) hr (component L M k) hi
  refine ⟨L.e j,fun i => ?_⟩
  by_cases hi : (L.Uᵀ*M.U) i k = 0
  · simp [hi]
  have he : L.e i = L.e j := by
    by_contra hn
    have ht := hg i j hn
    apply ht.not_ge
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (hb i hi),abs_le.mp (hb j hj)]
  rw [he,mul_comm]

end Joint

end Kondo
