module

public import Kondo.CeilStep

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

open Kondo.Wick

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L : X → X → ℝ} {r d e a m T : ℝ} {s : Spins π} {S R B : Finset V}
  {f : Obs X} {p : Tag} {W : List (Field X)} {i : V} {t : V → ℝ}
  {v : View J F L}

variable {c : Rates X V}

/-- Budget after setting aside the closed contraction and the next exchange. -/
def OpenCost (v : View J F L) (s : Spins π) (a r : ℝ) (q : Bool) (W : List (Field X)) :=
  ∀ {S f}, Good s S f → ∀ x y p,
    |v.pair q x y p f W -
      ((if p = 0 then 2 else 0) * (F-L) x y * v.base q f W +
        ∑ z, (F-L) x z * ∑ u, J z u * cross p (axis u) *
          v.pair q z y (p+axis u) (addAt z (some u) f) W)| ≤ a * vol S * (4*r^2)

/-- The tag of the pending electron pair is updated at every exchange. -/
structure Travels (π : X → V) (s : Spins π) (t : V → ℝ)
    (P : Finset V → Obs X → Tag → ℝ → Prop) : Prop where
  good : ∀ {S f p T}, P S f p T → Good s S f
  add : ∀ {S f p T}, P S f p T → ∀ z u, P (insert (π z) S)
    (addAt z (some u) f) (p+axis u) (T+t (π z))

variable {P : Finset V → Obs X → Tag → ℝ → Prop}

theorem Fits.local_pair (h : Fits c π r v) (q : Bool) (x y : X)
    (hb : p = 0 → |v.base q f W| ≤ a * vol S * T) :
    |(if p = 0 then (2:ℝ) else 0) * (F-L) x y * v.base q f W| ≤
      a * vol S * (if p = 0 then 2*c.H x y*T else 0) := by
  split
  · rename_i hp
    have hh : |(F-L) x y| ≤ c.H x y := h.high false x y
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num)) (hb hp)
      (abs_nonneg _) (mul_nonneg (by norm_num) (h.H0 _ _))).trans_eq (by ring)
  simp

theorem Fits.forward_pair (h : Fits c π r v) (q : Bool) (x y : X)
    (ha : 0 ≤ a) (hT : 0 ≤ T) (ht : ∀ i, 0 ≤ t i) (tr : Travels π s t P)
    (hf : P S f p T) (hb : ∀ {S f T}, P S f 0 T → |v.base q f W| ≤ a * vol S * T)
    (hu : OpenCost v s a r q W)
    (ih : ∀ z u, addAt z (some u) f ≠ 0 →
      |v.pair q z y (p+axis u) (addAt z (some u) f) W| ≤
       a * vol (insert (π z) S) * tube c π r (T + t (π z)) t z y) :
    |v.pair q x y p f W| ≤ a * vol S *
      ((if p = 0 then 2*c.H x y*T else 0) + turnCost c π r T t x y) := by
  have h₁ := hu (tr.good hf) x y p
  have h₂ := h.local_pair (p := p) (f := f) (W := W) (S := S) (a := a) (T := T) q x y
    (fun hp => hb (hp ▸ hf))
  have h₃ := h.outgoing q x y ha hT ht ih
  have ht' := mul_le_mul_of_nonneg_left (h.turn_step (T := T) ht x y)
    (mul_nonneg ha (vol_pos S).le)
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,ht']

end Gas

end Kondo
