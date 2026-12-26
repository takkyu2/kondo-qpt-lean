module

public import Kondo.CenterScatter
public import Kondo.CenterShift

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
  {p : Routes X} {d : Tariff r} {h : Pack s}
  {U : Pack s → List (Field X) → ℝ} {z : X}

def Tracks (C : Field X → Field X → ℝ) (U : Pack s → List (Field X) → ℝ)
    (d : Tariff r) (p : Routes X) (e m M : ℝ) : Prop :=
  ∀ h : Pack s, Noise.Meter C 4 8
    (fun A => h.w r e m * (M + d.atWord p e h.tail A)) (U h)

def localCost (d : Tariff r) (p : Routes X) (e m M : ℝ) (h : Pack s) (y : X)
    (A : List (Field X)) :=
  h.w r e m * (M + d.atWord p e h.tail A + d.bump p A y)

theorem localCost_nn (hr : 0 < r) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (d : Tariff r) (p : Routes X) (e : ℝ) (h : Pack s) (y : X) (A : List (Field X)) :
    0 ≤ localCost d p e m M h y A :=
  mul_nonneg (h.w_pos hr hm e) (add_nonneg (add_nonneg hM (d.nn p e h.tail A))
    (((d.gain₀ p A y).2).trans (d.bump₀ p A y)))

theorem Tracks.head (hu : Tracks C U d p e m M) (hr : 0 < r) (hm : 0 ≤ m)
    (h : Pack s) (o : Bool) (y : X) (t : Bool) :
    Noise.Meter C 4 8 (fun A => 12 * localCost d p e m M h y A)
      (lead (o,y,t) (U h)) := by
  apply ((hu h).head _).mono (by norm_num) (by norm_num)
  intro A
  rw [d.inc]
  unfold localCost
  linarith only [mul_le_mul_of_nonneg_left (d.bump₀ p A y) (h.w_pos hr hm e)]

theorem Tracks.mark (hu : Tracks C U d p e m M) (hr : 0 < r) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (h : Pack s) (o : Bool) (y : X) (t : Bool) (i : Dir) :
    Noise.Meter C 4 8 (fun A => 48 * localCost d p e m M h y A)
      (lead (o,y,t) (U (h.mark y i))) := by
  apply (hu.head hr hm _ o y t).mono (by norm_num) (by norm_num)
  intro A
  have hh := add_nonneg (add_nonneg hM (d.nn p e h.tail A))
    (((d.gain₀ p A y).2).trans (d.bump₀ p A y))
  unfold localCost
  rw [show (h.mark y i).tail = h.tail from rfl]
  linarith only [mul_le_mul_of_nonneg_right (h.mark_le hr hm e y i) hh]

theorem Tracks.centered (hu : Tracks C U d p e m M) (hr : 0 < r) (hm : 0 ≤ m)
    (hM : 0 ≤ M) (h : Pack s) (o : Bool) (y : X) (t : Bool) :
    Noise.Meter C 4 8 (fun A => 2000 * localCost d p e m M h y A)
      (centered o y t (U h)) := by
  have he := ((hu h).prefix (cubic o y t)).sub ((hu.head hr hm h o y t).smul (1/2))
  refine he.mono (by norm_num) (by norm_num) (fun A => ?_)
  rw [d.cubic,← add_assoc]
  norm_num only [show (cubic o y t).length = 3 from rfl,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  change localCost d p e m M h y A * 1728 + 1/2 * (12*localCost d p e m M h y A) ≤ _
  linarith only [localCost_nn hr hm hM d p e h y A]

end Gas.Hub

end Kondo
