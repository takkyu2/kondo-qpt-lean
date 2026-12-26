module

public import Kondo.NestCap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

namespace Slab

variable {r q z : ℝ} {s n : ℕ} {X : Op V} {S : Finset V}

/-- One marked interaction suffices even when the other vertices are unrestricted. -/
theorem nested_diff (ha : LocalCost o A r) (ht : LocalCost o (A+B) r)
    (hb : LocalCost o B (r*q)) (hq : 0 ≤ q) (hx : Confined o S X) (hc : Cap X a)
    (hs : S.card ≤ s) (n : ℕ) :
    Cap (nest (A+B) n X - nest A n X) (n*q*rise r s n*a) := by
  induction n generalizing S X a s with
  | zero => simp [nest,Cap.zero]
  | succ n ih =>
    have hr := rise_nn ha.1 (s+1) n
    have hm := ha.2 S X a hx hc (nest (A+B) n - nest A n)
      (n*q*rise r (s+1) n) (by positivity)
      fun R Y w hd hy hw => ih hy hw (by omega)
    have hl := hb.2 S X a hx hc (nest (A+B) n) _ hr
      fun R Y w hd hy hw => nested ht hy hw (s := s+1) (by omega) n
    have he : comm (A+B) X = comm A X + comm B X := by
      simp only [comm,add_mul,mul_add]
      abel
    rw [nest_succ,nest_succ,he,map_add,add_sub_right_comm,rise_step]
    rw [LinearMap.sub_apply] at hm
    refine (hm.add hl).mono ?_
    calc
      _ = (n.succ:ℝ) * q * (rise r (s+1) n * (2*r*S.card)) * a := by
        push_cast
        ring
      _ ≤ _ := by have := ha.1; have := hc.1; gcongr

theorem bare (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) (hz : 0 ≤ z) (hr : ∀ i, ∑ j, |J i j| ≤ z)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (hb : 2*z + (3*g/4+u/2) ≤ r) :
    LocalCost o (H o J g u) r :=
  ((LocalCost.hopping ho hj hd hz hr).add (LocalCost.site ho hg hu)).mono hb

end Slab

end Kondo
