module

public import Kondo.Price
public import Kondo.LiftR

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {s : ℝ}

open Resp

def oddLine (o : V → ℕ) (F : Atom) (i : V) := jw o i * atSite i F

theorem odd_pair (o : V → ℕ) (F : Atom) (i : V) :
    anti (oddLine o F i)ᵀ (oddLine o F i) = atSite i (anti Fᵀ F) := by
  rw [oddLine,anti,transpose_mul,lift_transpose,jw_trans,← jw_here,left_string,left_string,
    ← lift_add]
  rfl

theorem odd_anti (ho : Function.Injective o) {F : Atom} (hf : Graded true F)
    {i k : V} (hi : i ≠ k) : anti (oddLine o F i)ᵀ (oddLine o F k) = 0 := by
  have he := place_swap (o := o) ho hi hf.transpose hf
  simp only [Bool.and_self,sign_true,neg_one_smul,place_true] at he
  rw [oddLine,oddLine,anti,transpose_mul,lift_transpose,jw_trans,← jw_here,he,neg_add_cancel]

theorem odd_comm (o : V → ℕ) {B : Atom} (hb : EvenLocal B) (F : Atom)
    {i j : V} (hi : i ≠ j) : atSite j B * oddLine o F i = oddLine o F i * atSite j B := by
  rw [oddLine,← mul_assoc,← jw_even _ _ _ hb,mul_assoc,disjoint_sites (Ne.symm hi),mul_assoc]

theorem odd_comm_t (o : V → ℕ) {B : Atom} (hb : EvenLocal B) (F : Atom)
    {i j : V} (hi : i ≠ j) :
    atSite j B * (oddLine o F i)ᵀ = (oddLine o F i)ᵀ * atSite j B := by
  rw [oddLine,transpose_mul,lift_transpose,jw_trans,← jw_here]
  exact odd_comm o hb _ hi

theorem normal_pair {B X Y : Op V}
    (hn : B * Bᵀ = Bᵀ * B) (hx : B * Xᵀ = Xᵀ * B)
    (ht : Bᵀ * Xᵀ = Xᵀ * Bᵀ) (hy : Bᵀ * Y = Y * Bᵀ) :
    anti (B * X)ᵀ (B * Y) = Bᵀ * B * anti Xᵀ Y := by
  rw [transpose_mul,anti,anti,mul_add]
  congr 1
  · rw [mul_assoc,mul_assoc,← mul_assoc Xᵀ,← ht,mul_assoc,← mul_assoc Xᵀ,← hx,mul_assoc]
  rw [mul_assoc,mul_assoc,← ht,← mul_assoc Y,← hy,mul_assoc Bᵀ Y,← mul_assoc B,hn,mul_assoc]

theorem Btranspose {B : Atom} (h : EvenLocal B) : EvenLocal Bᵀ := by
  simpa [Graded,EvenLocal] using (even_graded h).transpose

theorem with_factor (o : V → ℕ) {B : Atom} (hb : EvenLocal B) (hn : B * Bᵀ = Bᵀ * B)
    (F : Atom) (j : V) {i k : V} (hi : i ≠ j) (hk : k ≠ j) :
    anti (atSite j B * oddLine o F i)ᵀ (atSite j B * oddLine o F k) =
      atSite j (Bᵀ * B) * anti (oddLine o F i)ᵀ (oddLine o F k) := by
  rw [lift_mul,← lift_transpose]
  refine normal_pair ?_ (odd_comm_t o hb _ hi) ?_ ?_
  · rw [lift_transpose,← lift_mul,← lift_mul,hn]
  · rw [lift_transpose]
    exact odd_comm_t o (Btranspose hb) _ hi
  rw [lift_transpose]
  exact odd_comm o (Btranspose hb) _ hk

end Kondo
