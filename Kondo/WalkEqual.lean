module

public import Kondo.WalkCurve

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Diffusion

open Real Trinomial

variable {V : Type} [Fintype V] [DecidableEq V] {J K : V → V → ℝ} {η f v w : V → ℝ}
  {T B P X Y : Matrix V V ℝ} {o : V → ℕ} {ω : Op V →ₗ[ℝ] ℝ}
  {a g C D ε k e r s t c : ℝ} {n m L : ℕ} {i j : V}

theorem relabel (p : Equiv.Perm V) (h : ∀ i j, T (p i) (p j) = T i j)
    (n : ℕ) (i j : V) : (T^n) (p i) (p j) = (T^n) i j := by
  induction n generalizing j with
  | zero => simp [Matrix.one_apply,p.injective.eq_iff]
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp p]
    simp only [h,ih]

theorem to_origin {ω : Op (Honey L) →ₗ[ℝ] ℝ}
    (hg : 0 < g) (hw : Ground (H (ordering _) (honeyJ L) g 0) ω)
    (n : ℕ) (i : Honey L) :
    let M := walk L ^ n * spin honeyColor ω
    M i i = M (honeyOrigin L) (honeyOrigin L) := by
  let π' := honeySlide i
  have ho : π'.site i = honeyOrigin L := by
    cases hi : i.1 <;> simp [π',honeySlide,signedBondMotion,centerHoney,honeyOrigin,hi]
  have hv (x y : Honey L) : walk L (π'.site x) (π'.site y) = walk L x y := by
    simp only [walk,Matrix.smul_apply,Matrix.of_apply,π'.hop,show ∀ t, π'.sign t = 1 from
      fun _ => rfl,mul_one]
  have hh (x y : Honey L) : honeyColor (π'.site x)*honeyColor (π'.site y) =
      honeyColor x*honeyColor y := by
    cases hi : i.1 <;> cases hx : x.1 <;> cases hy : y.1 <;>
      simp [π',honeySlide,signedBondMotion,centerHoney,honeyColor,hi,hx,hy]
  dsimp only
  rw [← ho,Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp π'.site
    (fun k => (walk L ^ n) (π'.site i) k * spin honeyColor ω k (π'.site i))]
  simp only [spin,Matrix.of_apply,relabel π'.site hv,hh,
    (honey_finite L g 0 hg le_rfl).moves (ordering_injective _) hw π']

theorem fixed_point {ω : Op (Honey L) →ₗ[ℝ] ℝ}
    (hg : 0 < g) (hw : Ground (H (ordering _) (honeyJ L) g 0) ω) (n : ℕ) :
    monitor (walk L) (spin honeyColor ω) n =
      (walk L ^ n * spin honeyColor ω) (honeyOrigin L) (honeyOrigin L) := by
  rw [monitor,div_eq_iff (by positivity),mul_comm,← nsmul_eq_mul,← card_univ,← sum_const,trace]
  exact sum_congr rfl fun i _ => to_origin hg hw n i

end Diffusion

end Kondo
