module

public import Kondo.ProbeSpread
public import Kondo.ProbeSlack

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Probe

open Kondo.Flow Polymer

variable {V I : Type} [Fintype V] {A B C D S X P H' : Op V}
  {a b t d k q : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

open Growth
variable {o : V → ℕ} {J : V → V → ℝ} {η f : V → ℝ} {i j : V}
  {g u δ : ℝ} {n m : ℕ} {R U : Finset V}

variable [Fintype I] [Nonempty I]

theorem cover (p : Mild o J g u a) (hU : (U.card:ℝ) ≤ k) (n : ℕ)
    (π : I → Motion J) (back : V → V → I) (hb : ∀ i x, back x ((π i).site x) = i)
    (hc : Fintype.card V ≤ 2 * Fintype.card I) :
    ∃ s, spaced (fun i => (enlarged J U n).image (π i).site) s ∧
      0 < (s.card:ℝ) ∧ (Fintype.card V:ℝ) ≤ s.card * density k n := by
  obtain ⟨s,hs,he⟩ := packing (fun i => (π i).site) back hb (enlarged J U n)
  refine ⟨s,hs,?_,?_⟩
  · have hm : 0 < s.card := by
      by_contra! hl
      simp [Nat.eq_zero_of_le_zero hl] at he
    exact_mod_cast hm
  have hh : (Fintype.card V:ℝ) ≤ (s.card:ℝ)*(2*(1+((enlarged J U n).card:ℝ)^2)) := by
    rw [← mul_assoc,mul_comm (s.card:ℝ),mul_assoc]
    exact_mod_cast hc.trans (Nat.mul_le_mul_left 2 he)
  refine hh.trans ?_
  unfold density
  gcongr
  exact area p hU n

end Probe

end Kondo
