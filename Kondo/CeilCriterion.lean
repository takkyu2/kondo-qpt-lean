module

public import Kondo.CeilResidual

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
variable {b : ℝ} {u : Response J F L} {f₀ : Obs X}

structure Criterion (c : Rates X V) (π : X → V) (b r : ℝ) (u : Response J F L) : Prop
    extends Fits c π (b+r) (⟨u.raw,0⟩ : View J F L) where
  rad : 0 < r
  gram : 2*b ≤ r/4
  low : ∀ o x, 48*c.j*(b+r)*c.δ * (∑ y, |orientKernel L o x y|) ≤ r/4

theorem Criterion.fits (k : Criterion c π b r u) (Λ : Read X) :
    Fits c π (b+r) (⟨u.raw,Λ⟩ : View J F L) :=
  ⟨k.toStable,k.exchange,k.field,k.high⟩

def families (u : Response J F L) (f₀ : Obs X) (q : Bool) := project (u.val q) f₀

theorem families_skew (u : Response J F L) (f₀ : Obs X) (q : Bool) :
    Skew (families u f₀ q) := ((u.law q).skew f₀).map low

theorem View.seed (v : View J F L) (h₀ : Good s ∅ f₀) (hb : f₀ (blank X Mark) = 1)
    (ht : ∀ q W, (-1:ℝ)^W.length = e → |v.base q f₀ W| ≤ r^W.length) :
    Seed v s r e := by
  intro q f W hf hw
  change |v.readBase q W f| ≤ _
  rw [empty_uniq hf h₀ hb,map_smul,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.norm _)).trans (ht q W hw)

theorem Criterion.small_source (k : Criterion c π b r u)
    (h₀ : Good s ∅ f₀) (hb : f₀ (blank X Mark) = 1) :
    Small (kernel L) (families u f₀) b r := by
  rintro q ⟨o,x,t⟩ Λ hΛ
  let z : View J F L := ⟨u.raw,Λ.toLinearMap⟩
  have hk : Fits c π (b+r) z := k.fits _
  have hs : Seed z s (b+r) (-1) := z.seed h₀ hb hΛ
  exact (hk.residual u.exact (hk.bound (hk.exact_control u.exact) hs) h₀ q o x t).trans (k.low o x)

end Gas

end Kondo
