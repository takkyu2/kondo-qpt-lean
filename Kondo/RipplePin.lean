module

public import Kondo.HubCriterion
public import Kondo.TableSource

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
  {F L : X → X → ℝ} {g u dt β T σ δ a b r h η : ℝ}
  {c : Rates X V} {s : Spins π} {f₀ f : Obs X} {w : BaseResponse J F L}
  {i : V} {z : List X}

theorem Criterion.probe {N : Type} [Fintype N] (k : Criterion c π b r u w)
    (h₀ : Good s ∅ f₀) (hb : f₀ (blank X Mark) = 1)
    (hv : ∀ q, |w.val q f₀ []| ≤ 1) (l : Gram N (kernel L) b)
    (q : Bool) (hf : Good s {i} f) (hc : Charged π {i} (spinTag none) f) :
    |w.val q f []| ≤ 4*c.δ := by
  let y : View J F L := ⟨w,LinearMap.proj []⟩
  have hk : Sharp c π (b+r) u y := k.fits _
  have hs : Seed y s (b+r) 1 := by
    apply y.seed h₀ hb
    intro q W _
    change |families w f₀ q (W++[])| ≤ _
    rw [List.append_nil]
    exact (k.external h₀ hb hv l q W).trans
      (pow_le_pow_left₀ k.rad.le (le_add_of_nonneg_left l.pos) _)
  have hh := hk.pinned hk.control (hk.bound hk.control hs) q
    (R := {i}) (B := ∅) (W := []) (by simp) (by simpa using hf : Good s ({i} ∪ ∅) f)
    (spinTag_ne none) hc (by simp)
  exact hh.trans_eq (by simp [vol,price,toll])

theorem probe_charged [Fintype V] (π : X → V) (hz : Surface z) (i : V) :
    Charged π {i} (spinTag none) (history π z (Gas.probe i)) := by
  intro b h
  have hp : (collect π z b (Gas.probe i) i).tr ≠ 0 :=
    fun he => h (Finset.prod_eq_zero (mem_univ i) he)
  have hh := Mono.tr_tag _ hp
  rw [collect_degree _ _ _ _ hz.1,show z.toFinset = univ by ext x; simp [hz.2]] at hh
  rw [totalTag,sum_singleton]
  apply add_right_cancel (b := spinTag none)
  rw [tag_self]
  simpa [Gas.probe,attach,emptyPacket,grade] using hh

end Gas.Hub

end Kondo
