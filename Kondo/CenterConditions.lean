module

public import Kondo.CenterTriple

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
  {P : X → Routes X}

structure Budget (c : Rates X V) (P : X → Routes X) (r u b : ℝ) : Prop extends
    SmallRows c u where
  wide : r^2 ≤ b
  walks : ∀ z, Reaches c (P z) z
  ret : ∀ x z, c.j * (∑ y, c.H x y*(P z).single y) ≤ 3*b
  high : ∀ x, |u| * (∑ y, c.H x y) * (2^30*b) ≤ min r c.δ / 128
  low : |u| * (2^30*b) ≤ 24*c.j*c.δ
  back : ∀ x y, |u| * (∑ z, c.H x z *
    (12*2^30*(b*r^2 + b*(P z).single y + (P z).both y))) ≤ r^2/128

structure Half (c : Rates X V) (π : X → V) (r u : ℝ) (v : View J F L) : Prop
    extends Stage c π r u v where
  tie : ∀ z, |-(F-L) z z - 1/2| ≤ r^2

theorem Half.triple (k : Half c π r u v) (hc : Budget c P r u b)
    (hm : 1 ≤ m) (he : |e| = 1) (hu : Bounded v s r e m)
    (o : Bool) (z : X) (t : Bool) :
    Covered v s (centered o z t) (triplePay k.rad_sq ((sq_nonneg _).trans hc.wide))
      (P z) e m := by
  refine k.center_three hc.toSmallRows hm he hu (hc.walks z) hc.wide (hc.ret z z)
    rfl rfl rfl ?_ ?_ (by norm_num) ?_
  · cases o <;> cases t <;> simp [kernel,diagonalSpin,pairing]
  · cases o <;> cases t <;> simp [kernel,diagonalSpin,pairing]
  simpa [kernel,diagonalSpin,pairing] using k.tie z

omit [Fintype X] in
theorem centered_eq (o : Bool) (z : X) (t : Bool) (G : List (Field X) → ℝ)
    (A : List (Field X)) :
    centered o z t G A = G (cubic o z t ++ A) - G ((o,z,t)::A)/2 := by
  rw [centered,triple_at]
  simp [cubic,div_eq_inv_mul]

theorem centered_toss (K : X → X → ℝ) (o : Bool) (x : X) (t : Bool)
    (G : List (Field X) → ℝ) (A : List (Field X)) (H R : X → ℝ)
    (hK : ∀ z, |orientKernel K o x z| ≤ H z)
    (hi : ∀ z, |centered o z t G A| ≤ R z) :
    |toss u K o x t G A| ≤ |u| * ∑ z, H z * R z := by
  rw [Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [abs_mul,abs_mul,abs_sub_comm,← centered_eq,← mul_assoc |u|,mul_comm |u|]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hK z) (abs_nonneg _)) (hi z)
    (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans (hK z)) (abs_nonneg _))

end Gas.Hub

end Kondo
