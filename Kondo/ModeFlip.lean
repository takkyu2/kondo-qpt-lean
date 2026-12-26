module

public import Kondo.LogPoints

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

open Kondo.Flow Resp

variable {U : Matrix V V ℝ} {e y : V → ℝ} {m t : ℝ}

open Real

variable {a b d : ℝ} {x : V}

variable {η : V → ℝ}

theorem eta_anti (hp : bipartite J η) :
    oneBody J * diagonal η = -(diagonal η * oneBody J) := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.neg_apply,Matrix.diagonal_mul,oneBody,of_apply]
  by_cases h : J i j = 0
  · simp [h]
  have he := hp.2 i j h
  rw [he]
  ring

theorem mode_intertwine (E : Levels (oneBody J)) (hp : bipartite J η)
    (f : ℝ → ℝ) :
    diagonal (fun i => f (E.e i)) * E.rep (diagonal η) =
      E.rep (diagonal η) * diagonal (fun i => f (-E.e i)) := by
  have hh := congrArg E.rep (eta_anti hp)
  rw [rep_mul,rep_self,map_neg,rep_mul,rep_self] at hh
  ext i j
  have he := congrArg (fun A : Matrix V V ℝ => A i j) hh
  change (diagonal E.e * E.rep (diagonal η)) i j =
    (-(E.rep (diagonal η)*diagonal E.e)) i j at he
  rw [Matrix.diagonal_mul,Matrix.neg_apply,Matrix.mul_diagonal] at he
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hz : E.rep (diagonal η) i j = 0
  · rw [hz,zero_mul,mul_zero]
  have ht : E.e i = -E.e j := mul_right_cancel₀ hz
    (by rw [he,neg_mul,mul_comm (E.e j)])
  rw [ht,mul_comm]

theorem mode_reflect (E : Levels (oneBody J)) (hp : bipartite J η)
    (f : ℝ → ℝ) (x : V) :
    ∑ i, f (E.e i)*E.U x i^2 = ∑ i, f (-E.e i)*E.U x i^2 := by
  have hh := congrArg (fun A => E.U * A * E.Uᵀ) (mode_intertwine E hp f)
  let B := fun d : V → ℝ => E.U * diagonal d * E.Uᵀ
  have he : B (fun i => f (E.e i)) * diagonal η =
      diagonal η * B (fun i => f (-E.e i)) := by
    simp only [rep_eq,mul_assoc,E.right,mul_one] at hh
    rw [← mul_assoc E.U E.Uᵀ,E.right,one_mul] at hh
    simpa only [B,mul_assoc] using hh
  have hb (d : V → ℝ) : B d x x = ∑ i, (d i) * E.U x i^2 := by
    unfold B
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal,transpose_apply]
    ring
  have hz : η x ≠ 0 := left_ne_zero_of_mul (by rw [hp.1]; norm_num : η x * η x ≠ 0)
  have hr := congrArg (fun A : Matrix V V ℝ => A x x) he
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,hb,hb,mul_comm (η x)] at hr
  exact mul_right_cancel₀ hz hr

end DOS

end Kondo
