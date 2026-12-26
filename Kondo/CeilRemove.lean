module

public import Kondo.CeilUsed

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

variable {P : Finset V → Obs X → Tag → ℝ → Prop}

theorem Fits.remove (h : Fits c π r v) (q : Bool) (ha : 0 ≤ a)
    (hT : 0 ≤ T) (ht : ∀ i, 0 ≤ t i) (tr : Travels π s t P)
    (hf : Good s S f) (hi : i ∈ S) (Q : Obs X → Prop)
    (hq : Q (difference s i f)) (hv : ∀ x g, Q g → Q (vacant x g))
    (hins : ∀ x, π x = i → ∀ g, Good s S g → Q g →
      ∀ u, P S (addAt x (some u) g) (axis u) T)
    (h0 : ∀ {g}, Good s S g → |v.base true g W| ≤ a * vol S)
    (hb : ∀ {S f T}, P S f 0 T → |v.base q f W| ≤ a * vol S * T)
    (hu : OpenCost v s a r q W)
    (hr : |v.base q (resetSite s i f) W| ≤ a * vol (S.erase i) * T)
    (hc : 2 * (∑ x ∈ slots π i, bill c π r T t x) ≤ T/4) :
    |v.base q f W| ≤ a * vol S * T / 2 := by
  have hm := remove_slots hf hi Q hq hv (v.readBase q W)
    (fun x => a * vol S * bill c π r T t x) (fun x hx g hg hq =>
      h.used_cost q x ha hT ht tr (hins x hx g hg hq)
        (h0 (hg.add_mem (hx.symm ▸ hi) _)) hb hu)
  refine hm.trans ((add_le_add hr le_rfl).trans ?_)
  rw [← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg ha (vol_pos S).le),
    congrArg (fun z => a*z*T) (vol_erase hi)]

def plain (s : Spins π) (S : Finset V) (f : Obs X) (_ : Tag) (T : ℝ) :=
  Good s S f ∧ T = 1

theorem plain_travels (s : Spins π) : Travels π s 0 (plain s) where
  good h := h.1
  add h z u := ⟨h.1.add z _,by simp [h.2]⟩

theorem Fits.unmarked (h : Fits c π r v) (q : Bool) (ha : 0 ≤ a)
    (hf : Good s S f) (hi : i ∈ S)
    (hb : ∀ q {S f}, Good s S f → |v.base q f W| ≤ a * vol S)
    (hu : OpenCost v s a r q W) :
    |v.base q f W| ≤ a * vol S / 2 := by
  have hm := h.remove q ha zero_le_one (fun _ => le_rfl) (plain_travels s) hf hi
    (fun _ => True) trivial (fun _ _ _ => trivial)
    (fun x hx g hg _ _ => ⟨hg.add_mem (hx.symm ▸ hi) _,rfl⟩)
    (fun hg => hb true hg)
    (fun hh => by rw [hh.2,mul_one]; exact hb q hh.1)
    hu (by rw [mul_one];exact hb q (hf.resetSite i)) (h.unmarked_site i)
  rwa [mul_one] at hm

end Gas

end Kondo
