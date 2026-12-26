module

public import Kondo.ShoalEven
public import Kondo.ShoalStochastic

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Shoal

open Real DOS Readout Diffusion Trinomial

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {T B : Matrix V V ℝ}
  {e τ f η : V → ℝ} {ω : Op V →ₗ[ℝ] ℝ} {b c a h d D C L' : ℝ}
  {L n m : ℕ}

def ratio (K : V → V → ℝ) (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ)
    (U : V → V → ℝ) (k : V) :=
  Readout.load K η ω (U k)/(4*(offMoment K η ω/Fintype.card V))

theorem convert_weight (hN : 0 < (Fintype.card V:ℝ)) (hc : 0 < offMoment K η ω)
    (hf : (∑ k, f k*Readout.load K η ω (U k)) ≤ 2*b*offMoment K η ω) :
    (∑ k, f k*ratio K η ω U k) ≤ b/2*Fintype.card V := by
  simp only [ratio,← mul_div_assoc,← Finset.sum_div]
  rw [div_le_iff₀ (by positivity)]
  convert hf using 1
  field_simp
  norm_num

theorem ratio_trace (he : Eigen K U e) (hc : 0 < offMoment K η ω)
    (hs : ∀ i j, K i j = K j i) (hp : ∀ i, η i*η i = 1)
    (hN : 0 < (Fintype.card V:ℝ)) :
    (∑ k, ratio K η ω U k) = (Fintype.card V:ℝ)/2 := by
  simp only [ratio,← Finset.sum_div,he.load_trace hs hp]
  field_simp
  norm_num

theorem ratio_price [DecidableEq V] (he : Joint.Bands K T U e τ) {J : V → V → ℝ}
    (hg : Graph J η T) (hs : ∀ i j, K i j = K j i)
    (hz : ∀ i j, 0 ≤ K i j*(η i*η j*zz ω i j))
    (hN : 0 < (Fintype.card V:ℝ)) (hc : 0 < offMoment K η ω)
    (hn : 1 ≤ n) (hb : ∀ i, (T^(2*n)) i i = Trinomial.back n) :
    (∑ k, τ k^n * ratio K η ω U k) ≤ (5/(6*(4*(n:ℝ)+1)))*Fintype.card V := by
  have hu (i : V) : (T^(2*n)) i i ≤ (5/3)/(4*(n:ℝ)+1) := by
    rw [hb,le_div_iff₀ (by positivity),mul_comm]
    exact envelope hn
  have ht := convert_weight hN hc (even_trace hg he hs hz n hu)
  convert ht using 1
  field_simp
  ring

structure Estimates (p r τ : V → ℝ) : Prop where
  bound : ∀ i, |p i| ≤ 1
  mean : ∑ i, p i = 0
  second : ∑ i, p i ^ 2 ≤ 0.081*Fintype.card V
  third : ∑ i, p i ^ 3 ≤ 0.03*Fintype.card V
  half : ∑ i, r i = (Fintype.card V:ℝ)/2
  first : ∑ i, p i*r i ≤ 0.074*Fintype.card V
  even : ∀ n : ℕ, 1 ≤ n → n ≤ 20000 →
    ∑ i, τ i ^ n * r i ≤ (5/(6*(4*(n:ℝ)+1)))*Fintype.card V

end Shoal

end Kondo
