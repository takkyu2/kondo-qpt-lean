module

public import Kondo.WickInsert
public import Kondo.WickProduct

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

theorem charge_pair (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (T : ℝ) {x y : Leg V} (h : Before x y) :
    anti (chargeLine E o T x) (timed o J y) = pairing (green E T) x y • 1 := by
  obtain ⟨p,a,i,s⟩ := x
  obtain ⟨q,b,j,t⟩ := y
  have ha := kinetic_trans o J hj
  have he (k : V) := (orient_line (band_line E ho hj k s) ha p).anti_move ha
    (orient_car E ho k j s t p q) b
  simp only [chargeLine,timed,anti,Finset.sum_mul,Finset.mul_sum,← sum_add_distrib,
    smul_mul_assoc,mul_smul_comm,← smul_add]
  simp only [anti] at he
  simp_rw [he,smul_smul,← Finset.sum_smul]
  congr 1
  simp only [Before] at h
  cases p <;> cases q
  · simp [pairing]
  · have h₁ : b < a := by simpa using h
    by_cases hs : s = t
    · simp [pairing,green,h₁,hs,freq,sub_mul,Real.exp_sub,Real.exp_neg,div_eq_mul_inv]
      exact sum_congr rfl fun k _ => by ring
    simp [pairing,green,hs]
  · have h₂ : ¬ a < b := not_lt_of_ge (by rcases h with h|h; exact h.le; exact h.1.ge)
    by_cases hs : s = t
    · simp [pairing,green,h₂,hs,freq,sub_mul,Real.exp_sub,Real.exp_neg,div_eq_mul_inv,
        ← sum_neg_distrib]
      exact sum_congr rfl fun k _ => by ring
    simp [pairing,green,hs,Ne.symm hs]
  simp [pairing]

theorem free_step (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (x : Leg V) (w : List (Leg V)) (hw : (-1:ℝ)^w.length = -1)
    (ho' : ∀ y ∈ w, Before x y) :
    gibbs (kinetic o J) T false (product (timed o J) (x::w)) =
      cut (pairing (green E T)) x w (fun Y => gibbs (kinetic o J) T false (product (timed o J) Y)) := by
  simpa only [mul_one] using read_word (timed_trace E ho hj ht x) w
    (fun y hy => charge_pair E ho hj T (ho' y hy)) hw (by simp : chargeLine E o T x * 1 =
      1 * chargeLine E o T x)

end Wick

end Kondo
