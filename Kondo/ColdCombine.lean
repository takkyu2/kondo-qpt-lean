module

public import Kondo.ColdPowers

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Cold

open Diffusion

variable {V : Type} [Fintype V] {o : V → ℕ} {J K P : V → V → ℝ} {η q w f : V → ℝ}
  {A B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {X Y : Matrix V V ℝ}
  {a b c d s r z g T : ℝ}

variable {u v p t : V → ℝ}

/-- The zero mode does not need a bound on the mixed correlation. -/
theorem combine [DecidableEq V] (h : ∀ i j, |X i j-Y i j| ≤ r) (hr : 0 ≤ r)
    (hm : ∀ k, mixed Y (P k) (P k) = c*u k*t k) (k₀ : V)
    (hu : u k₀ = 1) (hw : w k₀ = 1) (hw' : ∀ k, 0 ≤ w k)
    (hs : Stable P (fun k => w k*u k)) (hz : Stable P (fun k => if k = k₀ then 1 else 0))
    (ht : ∀ k, k ≠ k₀ → u k * mixed X (P k) (P k) ≤ c/2*(u k^2*t k)+p k) :
    c/2 * (∑ k, w k*u k^2*t k) ≤ c/2*t k₀ +
      (∑ k, if k = k₀ then 0 else w k * p k) + (Fintype.card V:ℝ)*(2*r) := by
  have hd := hs.erase k₀ (by simpa only [hu,hw,mul_one] using hz)
  have he := sum_error hd h hr
  let f (k : V) := if k = k₀ then 0 else w k*u k
  have hh (k : V) :
      c/2*(w k*u k^2*t k) ≤ (if k = k₀ then c/2*t k₀ else 0) +
        (if k = k₀ then 0 else w k*p k) +
        (f k*mixed Y (P k) (P k) - f k*mixed X (P k) (P k)) := by
    by_cases hk : k = k₀
    · simp [hk,hu,hw,f]
    simp only [f,ite_eq_right hk,hm]
    linarith only [mul_le_mul_of_nonneg_left (ht k hk) (hw' k)]
  have ha := sum_le_sum (s := univ) fun k _ => hh k
  rw [← Finset.mul_sum,sum_add_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ k₀),
    sum_sub_distrib] at ha
  unfold f at ha
  linarith only [ha,he]

end Cold

end Kondo
