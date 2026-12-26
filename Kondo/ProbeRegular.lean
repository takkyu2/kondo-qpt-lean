module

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

theorem regularize {ε D E x k : ℝ} (hk : 0 < k) (he : 0 < ε)
    (hd : 0 ≤ D) (hh : D ≤ k) (hb : E ≤ k) (hx : |x| ≤ k)
    (ht : ∀ r : ℝ, |r| ≤ k / (ε/(2*k)) →
      2*r*x - E ≤ D*r^2 + ε/(2*(k+ε/(2*k)))) :
    x^2 ≤ D*E + ε := by
  let δ := ε/(2*k)
  have hp : 0 < δ := by unfold δ; positivity
  have hr : 0 < D+δ := by positivity
  let r := x/(D+δ)
  have hl : |r| ≤ k/δ := by
    rw [abs_div,abs_of_pos hr]
    exact (div_le_div_of_nonneg_right hx hr.le).trans (div_le_div_of_nonneg_left hk.le hp (le_add_of_nonneg_left hd))
  have hm : x^2 ≤ (D+δ)*(E+ε/(2*(k+δ))) := by
    have hs : 2*r*x-E ≤ (D+δ)*r^2 + ε/(2*(k+δ)) :=
      (ht r hl).trans (add_le_add_left (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hp.le) (sq_nonneg _)) _)
    have hu := mul_le_mul_of_nonneg_left hs hr.le
    have h : (D+δ)*r = x := by unfold r; field_simp
    linear_combination hu + ((D+δ)*r - x) * h
  have hi : δ*E ≤ ε/2 := by
    apply le_trans (mul_le_mul_of_nonneg_left hb hp.le)
    unfold δ
    exact le_of_eq (by field_simp)
  have hj : (D+δ)*(ε/(2*(k+δ))) ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_right (add_le_add_left hh δ) (by positivity :
      0 ≤ ε/(2*(k+δ)))).trans_eq ?_
    field_simp
  linarith only [hi,hj,hm]

end Probe

end Kondo
