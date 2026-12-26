module

public import Kondo.HotCosts

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Hot

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X Y B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m n : ℕ}
  {S R : Finset V} {i j : V}

open Slab

def Bound (o : V → ℕ) (ω : Op V →ₗ[ℝ] ℝ) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∀ (S : Finset V) (X : Op V) (a : ℝ), Inside o S X → Cap X a →
    |ω X| ≤ d * 2^S.card * a

def right (ω : Op V →ₗ[ℝ] ℝ) (Y : Op V) : Op V →ₗ[ℝ] ℝ where
  toFun Z := ω (Z*Y)
  map_add' A B := by rw [add_mul,map_add]
  map_smul' t A := by rw [smul_mul_assoc,map_smul]; rfl

theorem reach (l : Mild o J g u) {a b d : ℝ} {p : Bool} (hw : Bound o ω d)
    (hy : GradedOn o S p Y) (hb : Cap Y b) (hx : Confined o R X) (hp : GradedOn o R p X)
    (ha : Cap X a) (hr : R.card ≤ m) (n : ℕ) :
    |ω (nest (H o J g u) n X * Y)| ≤
      (d * 2^(S.card + m + n) * b * rise 14 m n) * a := by
  have hd := hw.1
  have hb0 := hb.1
  induction n generalizing R m X a with
  | zero =>
    change |ω (X * Y)| ≤ _
    apply (hw.2 _ _ _ (hp.paired hy) (ha.mul hb)).trans
    have ha0 := ha.1
    simp only [Nat.add_zero,rise,Nat.ascFactorial_zero,Nat.cast_one,pow_zero,mul_one]
    rw [mul_assoc _ b, mul_comm b a]
    have hh : (R ∪ S).card ≤ S.card+m := (card_union_le R S).trans (by omega)
    gcongr
    norm_num
  | succ n ih =>
    have hr0 := rise_nn (by norm_num : (0:ℝ) ≤ 14) (m+1) n
    let t := d * 2^(S.card+(m+1)+n) * b * rise 14 (m+1) n
    have ht : 0 ≤ t := by unfold t; positivity
    have hh := l.step hx hp ha ((right ω Y).comp (nest (H o J g u) n)) ht
      fun Z P w hz hf hg hc => ih hf hg hc (by omega : Z.card ≤ m+1)
    rw [nest_succ]
    refine hh.trans ?_
    rw [rise_step,show S.card+m+n.succ = S.card+(m+1)+n by omega,← mul_assoc _ (rise _ _ _) _,
      mul_assoc _ (2*14*(m:ℝ))]
    have ha0 := ha.1
    exact mul_le_mul_of_nonneg_left (by gcongr) ht

end Hot

end Kondo
