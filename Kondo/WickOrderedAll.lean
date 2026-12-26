module

public import Kondo.WickTie
public import Kondo.WickSublist

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Kondo.Flow

namespace Wick

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  (E : Levels (oneBody J)) {T : ℝ}

theorem physical_pf (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (W : List (Leg V)) (hw : (-1:ℝ)^W.length = 1)
    (h : W.Pairwise InOrder) :
    gibbs (kinetic o J) T false (product (timed o J) W) =
      pf (pairing (green E T)) W := by
  induction W using (measure (fun w : List (Leg V) => w.length)).wf.induction with
  | _ W ih =>
    cases W with
    | nil =>
      obtain ⟨A⟩ := Levels.exists_of_symm (kinetic_trans o J hj)
      rw [pf_nil,A.grand_eq ht]
      exact (A.state T).1
    | cons x W =>
      obtain ⟨hx,hd⟩ := List.pairwise_cons.mp h
      rw [List.length_cons,pow_succ,mul_neg_one] at hw
      have hm : (-1:ℝ)^W.length = -1 := neg_eq_iff_eq_neg.mp hw
      have hs := read_word (timed_trace E ho hj ht x) W
        (fun y hy => ordered_charge E ho hj T (hx y hy)) hm
        (by simp : chargeLine E o T x * 1 = 1 * chargeLine E o T x)
      simp only [mul_one] at hs
      rw [hs,pf_cons]
      refine cut_sublist fun w hsub he => ih w
        (show w.length < (x::W).length by simp;omega) ?_ (hd.sublist hsub)
      rw [← he,pow_succ,mul_neg_one,neg_inj] at hm
      exact hm

end Wick

variable {V : Type} [Fintype V]

theorem free_thermal_ordered (o : V → ℕ) (J : V → V → ℝ) (T : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (ht : 0 < T) :
    ∃ G : List (Wick.Leg V) → ℝ, G [] = 1 ∧
      (∀ x w, G (x::w) = Wick.cut (Wick.pairing (Wick.covariance o J T)) x w G) ∧
      (∀ A B R, G (A++B++R) = (-1:ℝ)^(A.length*B.length) * G (B++A++R)) ∧
      ∀ w, (-1:ℝ)^w.length = 1 →
        w.Pairwise (fun x y => Wick.Before x y ∨ (x.2.1 = y.2.1 ∧ x.2.2.1 ≠ y.2.2.1)) →
        gibbs (kinetic o J) T false ((w.map (Wick.timed o J)).prod) = G w := by
  obtain ⟨E⟩ := bare_modes hj
  rw [Wick.covariance_eq E ho hj ht]
  exact ⟨_,Wick.pf_nil _,Wick.pf_cons _,Wick.pf_skew (Wick.pairing_skew _),
    Wick.physical_pf E ho hj ht⟩

end Kondo
