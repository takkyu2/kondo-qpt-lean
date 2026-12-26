module

public import Kondo.NoisePrefix
public import Kondo.NoiseClose

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick

variable {I J D V : Type} {C : I → I → ℝ} {G H : List I → ℝ}
  {p : J → I} {a : J → ℝ} {K : J → J → ℝ} {W : List J}
  {r s b m t : ℝ}

theorem Gaussian.odd [Fintype I] (h : Gaussian C b) (hb : 0 ≤ b) (hr : 0 < r)
    (hc : ∀ x y, C y x = -C x y) (hs : Skew G) (S : Finset (List I))
    (k : I → List I → ℝ)
    (hw : ∀ x, ∑ w ∈ S, |k x w| * (b+r)^w.length ≤ r/2)
    (he : ∀ x W, G (x::W) = cut C x W G + ∑ w ∈ S, k x w * G (w++W))
    (A : List I) : |G A| ≤ |G []| * (b+r)^A.length := by
  obtain ⟨M,hM,hg⟩ := hs.finite hr
  have h0 := abs_nonneg (G [])
  have hi (s : ℝ) (h₀ : 0 ≤ s) (ht : Test C b r (|G []|+s) G) :
      Test C b r (|G []|+s/2) G := by
    apply h.step hc hs (le_add_of_nonneg_right (by positivity))
    intro x
    have hx : remainder C G x = ∑ w ∈ S, k x w • (fun u => G (w++u)) := by
      ext W
      simp only [remainder,he x W,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left]
    rw [hx]
    have hh := test_sum (C := C) (b := b) (r := r)
      (F := fun w => k x w • (fun u => G (w++u)))
      (z := fun w => |k x w| * ((|G []|+s)*(b+r)^w.length))
      S (fun w _ => Test.smul (k x w) (ht.prefix w))
    apply Test.mono hb hr.le hh
    simp_rw [mul_left_comm (|k x _|) (|G []|+s),← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (hw x) (show 0 ≤ |G []|+s by positivity),
      mul_nonneg h0 hr.le]
  have hR (n : ℕ) : Test C b r (|G []|+M*(1/2)^n) G := by
    induction n with
    | zero =>
      rw [pow_zero,mul_one]
      exact Test.mono hb hr.le (h.free hs hg) (le_add_of_nonneg_left h0)
    | succ n ih =>
      rw [pow_succ,← mul_assoc,← div_eq_mul_one_div]
      exact hi _ (by positivity) ih
  have ht : Tendsto (fun n : ℕ => |G []|+M*(1/2)^n) atTop (𝓝 |G []|) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul M |>.const_add |G []|
  exact ge_of_tendsto (ht.mul_const _) (Eventually.of_forall fun n => Test.bound (hR n) A)

end Noise

end Kondo
