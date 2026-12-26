module

public import Kondo.MeterClose
public import Kondo.HubWeight

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L K : X → X → ℝ} {u r e m a T : ℝ} {s : Spins π} {S : Finset V}
  {f : Obs X} {W A : List (Field X)} {v : View J F L} {c : Rates X V}
  {q o t : Bool} {x y : X} {B : Series X}
  {D : Module.End ℝ (List (Field X) → ℝ)} {ε k M l b α β : ℝ}
  {G : List (Field X) → ℝ} {C : Field X → Field X → ℝ}

/-- Propagation to a fixed site on one line, or on two lines via a common vertex. -/
structure Routes (X : Type) where
  single : X → ℝ
  both : X → ℝ
  sn : ∀ x, 0 ≤ single x
  bn : ∀ x, 0 ≤ both x

structure Tariff (r : ℝ) where
  even : ℝ
  odd : ℝ
  one : ℝ
  two : ℝ
  e0 : 0 ≤ even
  eo : even ≤ odd
  oe : r^2*odd ≤ even
  o0 : 0 ≤ one
  t0 : 0 ≤ two

variable (p : Routes X) (d : Tariff r)

def Routes.sum (A : List (Field X)) := (A.map fun z => p.single z.2.1).sum

/-- The square minus its diagonal counts ordered pairs of distinct occurrences. -/
def Routes.sum₂ (A : List (Field X)) :=
  (A.map fun z => p.both z.2.1).sum +
    (p.sum A ^ 2 - (A.map fun z => p.single z.2.1 ^ 2).sum)

def Tariff.base (e : ℝ) (W : List (Field X)) :=
  if shade e W = 1 then d.even else d.odd

def Tariff.atWord (d : Tariff r) (p : Routes X) (e : ℝ) (W A : List (Field X)) :=
  d.base e W + d.one*p.sum A + d.two*p.sum₂ A

omit [Fintype X] in
@[simp] theorem Routes.sum_nil : p.sum [] = 0 := by simp [Routes.sum]

omit [Fintype X] in
@[simp] theorem Routes.sum_cons (z : Field X) (A : List (Field X)) :
    p.sum (z::A) = p.single z.2.1 + p.sum A := by simp [Routes.sum]

omit [Fintype X] in
@[simp] theorem Routes.sum₂_nil : p.sum₂ [] = 0 := by simp [Routes.sum₂]

omit [Fintype X] in
theorem Routes.sum₂_cons (z : Field X) (A : List (Field X)) :
    p.sum₂ (z::A) = p.both z.2.1 + 2*p.single z.2.1*p.sum A + p.sum₂ A := by
  simp only [Routes.sum₂,List.map_cons,List.sum_cons,Routes.sum_cons]
  ring

omit [Fintype X] in
theorem Routes.nonneg (A : List (Field X)) : 0 ≤ p.sum A ∧ 0 ≤ p.sum₂ A := by
  induction A with
  | nil => simp
  | cons z A ih =>
    rw [Routes.sum_cons,Routes.sum₂_cons]
    have h1 := p.sn z.2.1
    have h2 := p.bn z.2.1
    obtain ⟨h3,h4⟩ := ih
    constructor <;> positivity

omit [Fintype X] in
theorem Tariff.charge (e : ℝ) (W : List (Field X)) :
    Noise.Charge (d.atWord p e W) := by
  constructor
  · intro A
    simp only [atWord,Routes.sum_nil,Routes.sum₂_nil,mul_zero,add_zero]
    exact (le_add_of_nonneg_right (mul_nonneg d.o0 (p.nonneg A).1)).trans
      (le_add_of_nonneg_right (mul_nonneg d.t0 (p.nonneg A).2))
  intro A B h
  simp only [atWord,Routes.sum₂,Routes.sum]
  rw [(h.map (fun z => p.single z.2.1)).sum_eq,
    (h.map (fun z => p.both z.2.1)).sum_eq,(h.map (fun z => p.single z.2.1^2)).sum_eq]

end Gas.Hub

end Kondo
