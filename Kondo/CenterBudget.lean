module

public import Kondo.CenterTracks
public import Kondo.CenterRoutes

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

theorem Stage.bounce (k : Stage c π r u v) (hs : SmallRows c u)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hu : Tracks C U d p e m M)
    (h : Pack s) (o : Bool) (y : X) (t : Bool) :
    Noise.Meter C 4 8 (fun A => 300*c.j * localCost d p e m M h y A)
      (bounce u J U h o y t) := by
  have hi (i : Dir) := (hu.mark k.pos hm hM h o y (flip (axis i) t) i).smul
    (J y i * twist o (axis i) t)
  have hw := Noise.meter_sum univ fun i _ => hi i
  have ht := (hu.centered k.pos hm hM h o y t).smul u
  refine (hw.sub ht).mono (by norm_num) (by norm_num) (fun A => ?_)
  have hp := localCost_nn k.pos hm hM d p e h y A
  have he : (∑ i, |J y i * twist o (axis i) t| * (48 * localCost d p e m M h y A)) ≤
      ∑ _i : Dir, 12*c.j*localCost d p e m M h y A := by
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul,abs_twist,mul_one]
    linarith only [mul_le_mul_of_nonneg_right (k.j4 y i) hp]
  rw [sum_const,card_univ,show Fintype.card Dir = 3 by simp [Dir],nsmul_eq_mul] at he
  norm_num only [Nat.cast_ofNat] at he
  linarith only [he,mul_le_mul_of_nonneg_right hs.scale hp,mul_nonneg k.jp hp]

theorem Stage.scatter (k : Stage c π r u v) (hs : SmallRows c u)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hu : Tracks C U d p e m M)
    (h : Pack s) (o : Bool) (x : X) (t : Bool) :
    Noise.Meter C 4 8 (fun A => h.w r e m *
      (300*c.j*(∑ y, c.H x y*(M+d.atWord p e h.tail A+d.bump p A y))))
      (scatter u J (F-L) U h o x t) := by
  have hi (y : X) := (k.bounce hs hm hM hu h o y t).smul (orientKernel (F-L) o x y)
  refine (Noise.meter_sum univ fun y _ => hi y).mono (by norm_num) (by norm_num) (fun A => ?_)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun y _ => ?_
  have hp := localCost_nn k.pos hm hM d p e h y A
  have hj := k.jp
  refine (mul_le_mul_of_nonneg_right (k.high o x y)
    (show 0 ≤ 300*c.j * localCost d p e m M h y A by positivity)).trans_eq ?_
  unfold localCost
  ring

end Gas.Hub

end Kondo
