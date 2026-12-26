module

public import Kondo.InfoPrior
public import Kondo.InfoEntropy
public import Kondo.InfoPositive

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Info

open Thermo

variable {V : Type} [Fintype V] {I : Type} [Fintype I] [DecidableEq I]
  {A B X Y : Op V} {U R C D : Matrix I I ℝ} {p q d α β m : I → ℝ} {w : I → I → ℝ}
  {a b u v t T : ℝ}

theorem gram_symm (U : Matrix I I ℝ) (p : I → ℝ) : (gram U p)ᵀ = gram U p := by
  rw [gram,transpose_mul,transpose_mul,diagonal_transpose,transpose_transpose,Matrix.mul_assoc]

theorem measured (ha : Aᵀ = A) (hb : Bᵀ = B) (ht : 0 < T)
    {d : Config V → ℝ} (hd : ∀ i, 0 < d i) :
    let ω := gibbs A T false
    let z := ω (diagonal (fun i => d i^2))
    T*(z-1)+z*free B T ≤
      z*free A T - ω (diagonal (fun i => d i^2) * A) +
      T*ω (diagonal (fun i => d i^2 * Real.log (d i^2))) + ω (diagonal d*B*diagonal d) := by
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  obtain ⟨N⟩ := Levels.exists_of_symm hb
  let D := diagonal d * gram L.U (Thermo.mass L T) * diagonal d
  have hs : Dᵀ = D := by
    simp only [D,transpose_mul,diagonal_transpose,gram_symm,Matrix.mul_assoc]
  obtain ⟨M⟩ := Levels.exists_of_symm hs
  have he : gram M.U M.e = diagonal d * gram L.U (Thermo.mass L T) * diagonal d := diagonalize M
  have hq := Thermo.mass_pos L ha T
  have hp := joint_pos M.left L.right hd hq he
  have hh := mul_le_mul_of_nonneg_left
    (entropy M.left M.right L.left hd hp hq he) ht.le
  have hx := Thermo.compare M N hb ht _ hp
  rw [total M L.U he,weight L ha,Thermo.action] at hx
  simp only [mul_add,sum_add_distrib,posterior L M ha he] at hx
  rw [mul_add,prior L ha ht] at hh
  dsimp only
  rw [← weight L ha T (fun i => d i^2*Real.log (d i^2))]
  simp only [Finset.mul_sum] at hh ⊢
  simp only [show ∀ i, M.e i*(T*Real.log (M.e i))=T*(M.e i*Real.log (M.e i)) by intro i; ring] at hx
  simp only [mul_assoc] at hh hx ⊢
  linarith only [hh,hx]

end Info

end Kondo
