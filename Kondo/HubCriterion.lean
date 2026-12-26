module

public import Kondo.HubResidual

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
variable {b : ℝ} {w : BaseResponse J F L} {f₀ : Obs X}

structure Criterion (c : Rates X V) (π : X → V) (b r u : ℝ) (w : BaseResponse J F L) : Prop where
  fits : ∀ Λ : Read X, Sharp c π (b+r) u (⟨w,Λ⟩ : View J F L)
  rad : 0 < r
  gram : 2*b ≤ r/4
  low : ∀ o x, 48*c.j*(b+r)*c.δ * (∑ y, |orientKernel L o x y|) ≤ r/4

def families (w : BaseResponse J F L) (f₀ : Obs X) (q : Bool) := project (w.val q) f₀

omit [Fintype X] in
theorem families_skew (w : BaseResponse J F L) (f₀ : Obs X) (q : Bool) :
    Skew (families w f₀ q) := (w.skew q f₀).map low

theorem Criterion.small_source (k : Criterion c π b r u w)
    (h₀ : Good s ∅ f₀) (hb : f₀ (blank X Mark) = 1) :
    Small (kernel L) (families w f₀) b r := by
  rintro q ⟨o,x,t⟩ Λ hΛ
  let z : View J F L := ⟨w,Λ.toLinearMap⟩
  have hk : Sharp c π (b+r) u z := k.fits _
  have hs : Seed z s (b+r) (-1) := z.seed h₀ hb hΛ
  exact (hk.residual (hk.bound hk.control hs) h₀ q o x t).trans (k.low o x)

variable {N : Type} [Fintype N]

theorem Criterion.external (k : Criterion c π b r u w)
    (h₀ : Good s ∅ f₀) (hb : f₀ (blank X Mark) = 1)
    (hv : ∀ q, |w.val q f₀ []| ≤ 1) (g : Gram N (kernel L) b)
    (q : Bool) (W : List (Field X)) : |families w f₀ q W| ≤ r^W.length :=
  g.coupled (families_skew _ _) k.rad k.gram hv (k.small_source h₀ hb) q W

/-- Uniform spin bound including the finite difference of the two states. -/
theorem Criterion.spin (k : Criterion c π b r u w)
    (h₀ : Good s ∅ f₀) (hb : f₀ (blank X Mark) = 1)
    (hv : ∀ q, |w.val q f₀ []| ≤ 1) (g : Gram N (kernel L) b)
    (q : Bool) (hf : Good s S f) : |w.val q f []| ≤ vol S := by
  let z : View J F L := ⟨w,LinearMap.proj []⟩
  have hk : Sharp c π (b+r) u z := k.fits _
  have hs : Seed z s (b+r) 1 := by
    apply z.seed h₀ hb
    intro q W _
    change |families w f₀ q (W++[])| ≤ _
    rw [List.append_nil]
    exact (k.external h₀ hb hv g q W).trans
      (pow_le_pow_left₀ k.rad.le (le_add_of_nonneg_left g.pos) _)
  have hh := hk.bound hk.control hs q (W := []) hf (by simp)
  rw [List.length_nil,pow_zero,mul_one,one_mul] at hh
  exact hh

end Gas.Hub

end Kondo
