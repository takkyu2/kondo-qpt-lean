module

public import Kondo.RatePoly

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {g ℓ s : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

def exchangeErrorScale (g : ℝ) := g * (Real.log (((20:ℕ):ℝ)/g))^2

theorem exchange_error_limit : Tendsto exchangeErrorScale (𝓝[>] 0) (𝓝 0) := by
  have hh : Tendsto (fun g : ℝ => 20/g) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop (1/20) 0 2 (by norm_num)).comp hh
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  have h0 : 0 < g := hg
  rw [Function.comp_apply,exchangeErrorScale,Nat.cast_ofNat]
  field_simp
  ring

def ExchangeControl (o : V → ℕ) (J K : V → V → ℝ) (η : V → ℝ) (g : ℝ) :=
  (∀ r ∈ Set.Icc 0 (g^2), |minEnergy (H o J g 0 + (r-g^2) • rkky K η) -
    (minEnergy (H o J 0 0) + r*minEnergy (rkky K η))| ≤
      0.02664 * Fintype.card V * g^2 * exchangeErrorScale g) ∧
  (∀ ω, Ground (H o J g 0) ω →
    ω (rkky K η) - minEnergy (rkky K η) ≤ 0.05328 * Fintype.card V * exchangeErrorScale g ∧
    offMass K / ((12:ℕ):ℝ) - offMoment K η ω ≤ 0.03552 * Fintype.card V * exchangeErrorScale g) ∧
  ∀ T : ℝ, 0 < T → ∀ c : Bool,
    gibbs (H o J g 0) T c (rkky K η) - minEnergy (rkky K η) ≤
      Fintype.card V * (0.05328*exchangeErrorScale g + T/g^2 * Real.log ((8:ℕ):ℝ))

theorem exchange_control (o : V → ℕ) (J K : V → V → ℝ) (η : V → ℝ) (g : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (U : Matrix V V ℝ) (e : V → ℝ) (hE : FreeModes J U e)
    (p : ℝ → ℝ) (hr : RateBound J K η g 0 U e p)
    (he : p g - p 0 ≤ 0.02664 * Fintype.card V * g^2 * exchangeErrorScale g) :
    ExchangeControl o J K η g := by
  refine ⟨fun r h => (rkky_shift o J K η g 0 ho hj hp hg le_rfl U e hE p hr r h).trans he,
    fun ω hw => ?_,fun T ht c => ?_⟩
  · have h1 := (rkky_ground o J K η g 0 ho hj hp hc hg le_rfl U e hE p hr ω hw).2
    have h2 := ground_moment o J K η g 0 ho hj hp hc hg le_rfl U e hE p hr ω hw
    rw [le_div_iff₀ (by positivity)] at h1
    rw [Nat.cast_ofNat]
    constructor <;> apply le_of_mul_le_mul_left _ (by positivity : 0 < g^2)
    · linarith only [h1,he]
    linarith only [h2,he]
  have h1 := (rkky_thermal o J K η g 0 T ho hj hp hc hg le_rfl ht U e hE p hr c).2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < g^2)
  rw [Nat.cast_ofNat,← mul_assoc (g^2),mul_right_comm (g^2),mul_add,← mul_assoc (g^2) (T / g^2),
    mul_div_cancel₀ _ (by positivity : g^2 ≠ 0)]
  linarith only [h1,he]

end Kondo
