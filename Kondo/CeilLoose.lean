module

public import Kondo.CeilSingle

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

theorem Fits.free_single (h : Fits c π r v) (q : Bool)
    (ha : 0 ≤ a)
    (hb : ∀ {S f}, Good s S f → ∀ o x b,
      |v.single q o x b f W - v.source (F-L) q o x b f W| ≤ a * vol S)
    (hf : Good s S f) (o : Bool) (x : X) (b : Bool) :
    |v.single q o x b f W| ≤ 2*(a * vol S) := by
  let P := fun (S : Finset V) (f : Obs X) (T : ℝ) => Good s S f ∧ T = 1
  have hs : Charges π P (fun _ => 0) := by
    rintro S f T ⟨hg,rfl⟩ y u
    exact ⟨hg.add y _,add_zero _⟩
  have hk : ∀ {S f T}, P S f T → ∀ o x b,
      |v.single q o x b f W - v.source (F-L) q o x b f W| ≤ a * vol S * T := by
    rintro S f T ⟨hg,rfl⟩ o x b
    rw [mul_one]
    exact hb hg o x b
  simpa using h.single_bound q ha (d := 0) (le_refl _) (fun _ => le_refl _)
    (fun x => by simp) hs hk (show P S f 1 from ⟨hf,rfl⟩) zero_le_one o x b

theorem Fits.closed_leg (h : Fits c π r v) (hk : v.r.Exact)
    (q : Bool) (ha : 0 ≤ a) (hf : Good s S f)
    (hb : ∀ {S f}, Good s S f → ∀ z z', |v.base q f (z::z'::W)| ≤ a*r^2 * vol S)
    (x y : X) (p : Tag) :
    |-(∑ b, sg p b * v.single q true y (flip p b) f ((false,x,b)::W))| ≤
      a * vol S * (4*r^2) := by
  rw [abs_neg]
  exact (abs_spin p (fun b => h.free_single q (by positivity : 0 ≤ a*r^2)
    (fun hg o y t => by
      rw [View.single_eq _ _ _ _ _ _ _ hk,add_sub_cancel_right]
      exact hb hg (o,y,t) (false,x,b)) hf true y (flip p b))).trans_eq (by ring)

end Gas

end Kondo
