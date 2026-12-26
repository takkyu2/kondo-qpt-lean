module

public import Kondo.WickBand
public import Kondo.TrailHeat

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  (E : Levels (oneBody J)) {T : ℝ}

open Slab Growth

def orient {D : Type} (p : Bool) (X : Matrix D D ℝ) : Matrix D D ℝ :=
  if p then Xᵀ else X

def freq (p : Bool) (e : ℝ) : ℝ := if p then -e else e

theorem orient_line {X A : Op V} {e : ℝ} (h : Line A X e) (ha : Aᵀ = A) (p : Bool) :
    Line A (orient p X) (freq p e) := by
  cases p
  · exact h
  exact h.tr ha

theorem orient_back (o : V → ℕ) (i : V) (s p : Bool) :
    (∑ k, E.U i k • orient p (bandOp E o k s)) = orient p (c o i s) := by
  cases p
  · exact band_back E o i s
  simpa [Matrix.transpose_sum,transpose_smul,orient] using
    congrArg Matrix.transpose (band_back E o i s)

theorem orient_car (ho : Function.Injective o) (k j : V) (s t p q : Bool) :
    anti (orient p (bandOp E o k s)) (orient q (c o j t)) =
      (if p ≠ q ∧ s = t then E.U j k else 0) • (1 : Op V) := by
  have hc (A B : Op V) : anti Aᵀ Bᵀ = (anti A B)ᵀ := by
    rw [anti,anti,transpose_add,transpose_mul,transpose_mul,add_comm]
  cases p <;> cases q
  · simp [orient,band_zero E ho]
  · simp [orient,band_car E ho]
  · have hh := congrArg Matrix.transpose (band_car E ho k j s t)
    rw [← hc,transpose_transpose,transpose_smul,transpose_one] at hh
    simpa [orient] using hh
  simp [orient,hc,band_zero E ho]

theorem Line.anti_move {A X Y : Op V} {e a : ℝ}
    (h : Line A X e) (ha : Aᵀ = A) (hxy : anti X Y = a • 1) (t : ℝ) :
    anti X (motion A Y t) = (Real.exp (t*e) * a) • 1 := by
  have hh : motion A (anti X Y) t = a • 1 := by
    rw [hxy,motion_scale,motion,mul_one,neg_smul,exp_cancel']
  have he (P Q : Op V) : motion A (P+Q) t = motion A P t + motion A Q t := by
    simp only [motion,mul_add,add_mul]
  rw [anti,he,motion_mul,motion_mul,h.move ha,smul_mul_assoc,mul_smul_comm,
    ← smul_add] at hh
  rw [anti,mul_smul,← hh,smul_smul,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_smul]

end Wick

end Kondo
