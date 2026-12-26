module

public import Mathlib

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped BigOperators

namespace Kondo

/-!
The local basis, in order, is ↑⇓, ↓⇑, ↑⇑, ↓⇓, ∅⇑, ∅⇓, ↑↓⇑, ↑↓⇓.
In a doublon up is created on the left. False is up, true is down.
All observables in the statements have real matrices. Energies are in units of t.
-/

abbrev Orb := Fin 8
abbrev Atom := Matrix Orb Orb ℝ
abbrev Config (V : Type) := V → Orb
abbrev Op (V : Type) := Matrix (Config V) (Config V) ℝ

def E (i j : Orb) : Atom := Matrix.single i j 1
def lower : Bool → Atom
  | false => E 5 0 + E 4 2 + E 1 6 + E 3 7
  | true => E 4 1 + E 5 3 - E 2 6 - E 0 7

def raiseS : Atom := E 2 0 + E 1 3 + E 4 5 + E 6 7
def locZ : Atom := (1/2 : ℝ) • (raiseS * raiseSᵀ - raiseSᵀ * raiseS)
def elZ : Atom := (1/2 : ℝ) •
  ((lower false)ᵀ * lower false - (lower true)ᵀ * lower true)
def raiseC : Atom := (lower false)ᵀ * lower true
def exchange : Atom := elZ * locZ +
  (1/2 : ℝ) • (raiseC * raiseSᵀ + raiseCᵀ * raiseS)
def singlet : Atom := (1/2 : ℝ) • (E 0 0 + E 1 1 - E 0 1 - E 1 0)
def charge : Atom := E 6 6 + E 7 7 - E 4 4 - E 5 5
def parity (b : Orb) : ℝ := if b.val < 4 then -1 else 1

variable {V : Type} [Fintype V]

def atSite (i : V) (A : Atom) : Op V :=
  .of fun x y => if Function.update x i (y i) = y then A (x i) (y i) else 0

def jw (o : V → ℕ) (i : V) : Op V :=
  diagonal fun x => ∏ j : V, if o j < o i then parity (x j) else 1

def c (o : V → ℕ) (i : V) (s : Bool) : Op V := jw o i * atSite i (lower s)
def totalQ (V : Type) [Fintype V] : Op V := ∑ i : V, atSite i charge
def M (η : V → ℝ) : Op V := ∑ i : V, η i • atSite i locZ

/-- Directed sum over a real symmetric hopping matrix, zero diagonal. -/
def kinetic (o : V → ℕ) (J : V → V → ℝ) : Op V :=
  -∑ i : V, ∑ j : V, ∑ s : Bool, J i j • ((c o i s)ᵀ * c o j s)

/-- J_H = 0. The Hubbard convention adds u(n−1)²/2. -/
def H (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) : Op V :=
  kinetic o J + ∑ i : V, atSite i (g • exchange + (u/2) • (charge * charge))

def P (i : V) : Op V := atSite i singlet
def Q (i : V) : Op V := atSite i (charge * charge)
def T (i : V) : Op V := 1 - P i - Q i

def meanSinglet (ω : Op V →ₗ[ℝ] ℝ) : ℝ := (∑ i : V, ω (P i)) / Fintype.card V
def meanChargeSq (ω : Op V →ₗ[ℝ] ℝ) : ℝ := (∑ i : V, ω (Q i)) / Fintype.card V
def meanTriplet (ω : Op V →ₗ[ℝ] ℝ) : ℝ := (∑ i : V, ω (T i)) / Fintype.card V

/-- Real part of a density-matrix state on real observables. -/
def State (ω : Op V →ₗ[ℝ] ℝ) : Prop :=
  ω 1 = 1 ∧ (∀ A, ω Aᵀ = ω A) ∧ (∀ A, 0 ≤ ω (Aᵀ * A))

def Half (ω : Op V →ₗ[ℝ] ℝ) : Prop :=
  State ω ∧ ω (totalQ V * totalQ V) = 0

def Ground (A : Op V) (ω : Op V →ₗ[ℝ] ℝ) : Prop :=
  Half ω ∧ ∀ ρ, Half ρ → ω A ≤ ρ A

def expect (v : Config V → ℝ) : Op V →ₗ[ℝ] ℝ where
  toFun A := (v ⬝ᵥ A *ᵥ v) / (v ⬝ᵥ v)
  map_add' A B := by rw [add_mulVec, dotProduct_add, add_div]
  map_smul' a A := by simp [smul_mulVec, dotProduct_smul, mul_div_assoc]

def total (V : Type) [Fintype V] (X : Atom) : Op V := ∑ i, atSite i X

def plus : Atom := raiseS + raiseC
def axial : Atom := locZ + elZ

def SpinZero (v : Config V → ℝ) : Prop :=
  total V plus *ᵥ v = 0 ∧ (total V plus)ᵀ *ᵥ v = 0 ∧ total V axial *ᵥ v = 0

def Sector (ω : Op V →ₗ[ℝ] ℝ) (q : ℝ) : Prop :=
  State ω ∧ ∀ A, ω (totalQ V * A) = q * ω A

/-- A normalized, unique, half-filled spin singlet. All states, including mixed
states, obey the gap inequalities. The charge convention is centered at one. -/
def Insulator (A : Op V) (d u : ℝ) : Prop :=
  0 < d ∧ ∃ (e : ℝ) (v : Config V → ℝ),
    v ⬝ᵥ v = 1 ∧ A *ᵥ v = e • v ∧ totalQ V *ᵥ v = 0 ∧ SpinZero v ∧
    Ground A (expect v) ∧ (∀ ρ, Ground A ρ → ρ = expect v) ∧
    (∀ ρ, State ρ → e + (3*d/4) * (1 - ρ (vecMulVec v v)) ≤ ρ A) ∧
    (∀ ρ, Half ρ → e + d * (1 - ρ (vecMulVec v v)) ≤ ρ A) ∧
    (∀ q : ℝ, q ≠ 0 → ∀ ρ, Sector ρ q → e + (3*d/4 + u/2) * |q| ≤ ρ A)

def loss (r z : ℝ) := z*r/(3*r^2-4*z)

def tripZero : Atom := (1/2:ℝ) • (E 0 0 + E 1 1 + E 0 1 + E 1 0)

end Kondo
