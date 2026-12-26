module

public import Kondo.GasTelescoping
public import Kondo.GasBlank
public import Kondo.GasRough
public import Kondo.GasBranch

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

/-- K controls chains of high propagators. D pays for a chain touching
a second set of spin sites. All costs are in discrete time. -/
structure Rates (X V : Type) where
  j : ℝ
  h : ℝ
  δ : ℝ
  H : X → X → ℝ
  K : X → X → ℝ
  D : V → V → ℝ

def toll (c : Rates X V) (B : Finset V) (i : V) := c.δ + ∑ j ∈ B, c.D i j

def price (c : Rates X V) (B R : Finset V) := ∑ i ∈ R, toll c B i

def path (π : X → V) (P Q : X → X → ℝ) (t : V → ℝ) (x y : X) :=
  ∑ z, P x z * (t (π z) * Q z y)

def roundTrip (c : Rates X V) (π : X → V) (t : V → ℝ) (i : V) :=
  144 * c.j^2 * ∑ x ∈ slots π i, path π c.K c.K t x x

def baseCost (c : Rates X V) (π : X → V) (r : ℝ) (i : V) :=
  2 * ∑ _x ∈ slots π i, (c.h + 24*c.j*r^2)

structure Stable (c : Rates X V) (π : X → V) (r : ℝ) : Prop where
  pos : 0 < r
  jp : 0 ≤ c.j
  hp : 0 ≤ c.h
  δp : 0 < c.δ
  H0 : ∀ x y, 0 ≤ c.H x y
  K0 : ∀ x y, 0 ≤ c.K x y
  D0 : ∀ i j, 0 ≤ c.D i j
  self : ∀ i, 1 ≤ c.D i i
  row : ∀ x, 24*c.j*(∑ y, c.H x y) ≤ 1/2
  chain : ∀ x y, c.H x y + 12*c.j*(∑ z, c.H x z * c.K z y) ≤ c.K x y
  pin : ∀ x i, 24*c.j*(∑ y, c.H x y * c.D i (π y)) ≤ c.δ
  small : ∀ i, baseCost c π r i ≤ min 1 c.δ / 16
  loop : ∀ i, roundTrip c π (fun _ => 1) i ≤ 1/16
  cost : ∀ B i, roundTrip c π (toll c B) i ≤ toll c B i / 16

structure Fits (c : Rates X V) (π : X → V) (r : ℝ) (v : View J F L) : Prop extends
    Stable c π r where
  exchange : ∀ x a, |J x a| ≤ c.j
  field : ∀ q x, |v.r.field q x| ≤ c.h
  high : ∀ o x y, |orientKernel (F-L) o x y| ≤ c.H x y

def vol (S : Finset V) : ℝ := 4^S.card

theorem vol_pos (S : Finset V) : 0 < vol S := by unfold vol; positivity

theorem vol_insert (i : V) (S : Finset V) : vol (insert i S) ≤ 4 * vol S := by
  rw [vol,vol,mul_comm,← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (card_insert_le _ _)

theorem vol_erase (hi : i ∈ S) : 4 * vol (S.erase i) = vol S := by
  unfold vol
  rw [mul_comm,← pow_succ,card_erase_add_one hi]

end Gas

end Kondo
