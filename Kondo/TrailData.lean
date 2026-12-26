module

public import Kondo.TrailCount
public import Kondo.TrailReach
public import Kondo.TrailTail

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

structure Mild (o : V → ℕ) (J : V → V → ℝ) (g u a : ℝ) : Prop where
  inj : Function.Injective o
  sym : ∀ i j, J i j = J j i
  diag : ∀ i, J i i = 0
  unit : ∀ i j, J i j ≠ 0 → 1 ≤ |J i j|
  row : ∀ i, ∑ j, |J i j| ≤ 3
  g0 : 0 ≤ g
  u0 : 0 ≤ u
  onsite : 3*g/4+u/2 ≤ 1
  pos : 0 < a
  small : a ≤ 1/256

def level (V : Type) [Fintype V] := Fintype.card V + 1

/-- Retain the infinite tail as one exact term of full support. -/
abbrev Run (V : Type) [Fintype V] :=
  Option ((k : Fin (level V)) × Route V k.val)

def depth : Run V → ℕ
  | none => level V
  | some r => r.1.val

def extent (i : V) : Run V → Finset V
  | none => univ
  | some r => footprint i r.2

def amount (J : V → V → ℝ) (a : ℝ) (i : V) : Run V → ℝ
  | none => (1/30)^(level V)
  | some r => ((a/2)^r.1.val / (r.1.val.factorial:ℝ)) * score J i r.2

def profile (o : V → ℕ) (J : V → V → ℝ) (g u a : ℝ) (l : Label V) :
    Run V → ℝ → Op V
  | none => tail (H o J g u) o a l (level V)
  | some r => fun s => ((-(s*(a/2)))^r.1.val / (r.1.val.factorial:ℝ)) •
      body o J g u l r.2

theorem root_extent (i : V) (d : Run V) : i ∈ extent i d := by
  cases d
  · exact mem_univ i
  · exact foot_root _ _

theorem extent_size (i : V) (d : Run V) : (extent i d).card ≤ 2*depth d+1 := by
  cases d
  · simp only [extent,depth,level,card_univ]; omega
  · exact foot_size _ _

theorem amount_nn (J : V → V → ℝ) (ha : 0 ≤ a) (i : V) (d : Run V) : 0 ≤ amount J a i d := by
  cases d
  · exact pow_nonneg (by norm_num) _
  · exact mul_nonneg (div_nonneg (pow_nonneg (by positivity) _) (by positivity)) (score_nn _ _ _)

theorem profile_cont (o : V → ℕ) (J : V → V → ℝ) (g u a : ℝ) (l : Label V) (d : Run V) :
    Continuous (profile o J g u a l d) := by
  cases d
  · exact tail_cont _ _ _ _ _
  · simp only [profile]; fun_prop

theorem profile_sum (o : V → ℕ) (hj : ∀ i j, J i j = J j i) (g u a : ℝ) :
    Polymer.total (profile o J g u a) = moving (-(H o J g u)) (leg o) (a/2) := by
  funext l s
  rw [Polymer.total,Fintype.sum_option,Fintype.sum_sigma]
  simp only [profile,tail,← Finset.smul_sum,body_sum o hj]
  rw [← Fin.sum_univ_eq_sum_range (fun k =>
    ray (H o J g u) (leg o l) (-(s*(a/2))) k)]
  simp only [ray,sub_add_cancel]

end Growth

end Kondo
