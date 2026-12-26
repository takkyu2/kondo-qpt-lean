module

public import Kondo.CeilCriterion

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

variable {N : Type} [Fintype N]

theorem Criterion.external (k : Criterion c π b r u)
    (h₀ : Good s ∅ f₀) (hb : f₀ (blank X Mark) = 1)
    (hv : ∀ q, |u.val q f₀ []| ≤ 1) (g : Gram N (kernel L) b)
    (q : Bool) (W : List (Field X)) : |families u f₀ q W| ≤ r^W.length :=
  g.coupled (families_skew _ _) k.rad k.gram hv (k.small_source h₀ hb) q W

/-- Uniform spin bound including the finite difference of the two states. -/
theorem Criterion.spin (k : Criterion c π b r u)
    (h₀ : Good s ∅ f₀) (hb : f₀ (blank X Mark) = 1)
    (hv : ∀ q, |u.val q f₀ []| ≤ 1) (g : Gram N (kernel L) b)
    (q : Bool) (hf : Good s S f) : |u.val q f []| ≤ vol S := by
  let z : View J F L := ⟨u.raw,LinearMap.proj []⟩
  have hk : Fits c π (b+r) z := k.fits _
  have hs : Seed z s (b+r) 1 := by
    apply z.seed h₀ hb
    intro q W _
    change |families u f₀ q (W++[])| ≤ _
    rw [List.append_nil]
    exact (k.external h₀ hb hv g q W).trans
      (pow_le_pow_left₀ k.rad.le (le_add_of_nonneg_left g.pos) _)
  have hh := hk.bound (hk.exact_control u.exact) hs q (W := []) hf (by simp)
  rw [List.length_nil,pow_zero,mul_one,one_mul] at hh
  exact hh

end Gas

end Kondo
