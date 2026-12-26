module

public import Kondo.JointParts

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

theorem joint_B (h : Commute B A) (L : Levels B) (M : Levels (A+t • B))
    (hr : ∀ i, ∑ j, |L.rep A i j| ≤ r) (hg : ∀ i j, L.e i ≠ L.e j → 2*r < |t*(L.e i-L.e j)|) :
    ∃ b : V → ℝ, B*M.U = M.U * diagonal b := by
  choose b he using one_block h L M hr hg
  have hv : diagonal L.e * (L.Uᵀ*M.U) = L.Uᵀ*M.U * diagonal b := by
    ext i j
    rw [diagonal_mul,mul_diagonal,he j i]
  use b
  have hw := congrArg (fun X => L.U * X) hv
  rw [← Matrix.mul_assoc,← L.eigen,Matrix.mul_assoc B L.U,← Matrix.mul_assoc L.U L.Uᵀ,
    L.right,one_mul,← Matrix.mul_assoc,← Matrix.mul_assoc L.U L.Uᵀ,L.right,one_mul] at hw
  exact hw

theorem common (ha : Aᵀ = A) (hb : Bᵀ = B) (h : Commute B A) :
    ∃ (M : Levels A) (b : V → ℝ), B*M.U = M.U * diagonal b := by
  obtain ⟨L⟩ := Levels.exists_of_symm hb
  let r := ∑ i, ∑ j, |L.rep A i j|
  have hr (i : V) : ∑ j, |L.rep A i j| ≤ r :=
    single_le_sum (f := fun i => ∑ j, |L.rep A i j|) (fun _ _ => by positivity) (mem_univ i)
  obtain ⟨t,ht⟩ := large_step (show 0 ≤ r by unfold r; positivity) L.e
  obtain ⟨M⟩ := Levels.exists_of_symm (show (A+t • B)ᵀ = A+t • B by
    rw [transpose_add,transpose_smul,ha,hb])
  obtain ⟨b,he⟩ := joint_B h L M hr ht
  have hm : A*M.U = M.U * diagonal (M.e - t • b) := by
    have hv := M.eigen
    rw [add_mul,smul_mul_assoc,he,← mul_smul_comm] at hv
    have hd : diagonal (M.e - t • b) = diagonal M.e - t • diagonal b := by
      ext i j
      by_cases hi : i=j <;> simp [hi]
    rw [hd,mul_sub]
    exact eq_sub_of_add_eq hv
  exact ⟨⟨M.U,M.e-t • b,M.left,M.right,hm⟩,b,he⟩

end Joint

end Kondo
