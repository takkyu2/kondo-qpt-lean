module

public import Kondo.RKEstimate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {g ℓ s : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

open Levels DOS

variable {T R : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

theorem DOS.Small.err_end (h : Small g ℓ) :
    err g ℓ g = 0.02606*g*exchangeErrorScale g := by
  rw [err,exchangeErrorScale,Nat.cast_ofNat,h.scale]
  ring

theorem DOS.Small.error_le (h : Small g ℓ) : exchangeErrorScale g ≤ 0.00008 := by
  rw [exchangeErrorScale,Nat.cast_ofNat,← h.scale]
  exact h.cost

theorem DOS.Small.temp (h : Small g ℓ) (ht : T ≤ g/40) :
    T ≤ g/20/2 ∧ 2*(10/g)*T ≤ 1 := by
  constructor
  · linarith
  have hp := h.pos
  field_simp
  linarith

theorem DOS.WeakBox.final_loss (h : WeakBox J g ℓ)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hr : R ≤ (0.012*g+0.141*g)*ℓ) (i : V) :
    lossR J (g/20) (0.4375*g) (0.519*g+0.001*g) i +
      g*Real.sqrt 2*R*kernelNorm J (g/20) i ≤ 0.02606*g*exchangeErrorScale g := by
  have hm := h.full hj hp h.pos.le hr i (show 0 ≤ 0.015*g*ℓ from
    mul_nonneg (by have := h.pos; positivity) h.nonneg)
  rwa [mul_zero,add_zero,h.err_end] at hm

theorem DOS.WeakBox.legs (h : WeakBox J g ℓ)
    (hE : FreeModes J U e) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (ht : T ≤ g/40) (hk : ∀ i, kernelNorm J (g/20) i ≤ R) :
    BandTest J g 0 T U e (g/20) (10/g) 0 (0.4375*g) (0.519*g+0.001*g)
      ((0.012*g+0.141*g)*ℓ) (g*(R/4+0.02606*exchangeErrorScale g)) := by
  have hv := h.temp ht
  have hg := h.pos
  refine ⟨hE,h.mid.1,hv.1,zero_le_one.trans h.strip,hv.2,
    h.source hE hj hp ⟨hg.le,le_rfl⟩ (by positivity),h.band_sharp hE hj hp hg.le,fun i => ?_⟩
  unfold legBudget
  linarith only [h.final_loss hj hp le_rfl i,mul_le_mul_of_nonneg_left (hk i) hg.le]

def PointwiseExchange (ω : Op V →ₗ[ℝ] ℝ) (J : V → V → ℝ) (η : V → ℝ) (g : ℝ) :=
  ∀ i j, |crossed ω i j + g*leading J η (fun y => zz ω y j) (g/((20:ℕ):ℝ)) i| ≤
    0.02606*g*exchangeErrorScale g

theorem DOS.WeakBox.pointwise (h : WeakBox J g ℓ) (L : Levels (H o J g 0))
    (hE : FreeModes J U e) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (ht : 0 ≤ T) (ht' : T ≤ g/40) :
    PointwiseExchange (L.equilibrium T) J η g := by
  let E : Levels (oneBody J) := ⟨U,e,hE.1,hE.2.1,hE.2.2⟩
  have hh := h.temp ht'
  have hg := h.pos
  have hb := zero_le_one.trans h.strip
  have hl := band_line L E 0 ho hj hp hg.le le_rfl ht hb hh.2
    (h.source hE hj hp ⟨hg.le,le_rfl⟩ (by positivity))
  have hd := L.direct E 0 ho hj hp (H_eom ho) (plus_H _ _ _ _) (pair_H ho hj hp g 0)
    hg.le le_rfl ht h.mid.1 hh.1 hb hh.2 hl
  intro i j
  simp only [Nat.cast_ofNat]
  have he := hd.2.2 i j
  simp only [Nat.cast_ofNat,mul_zero,zero_mul,add_zero] at he
  exact he.trans (h.final_loss hj hp (h.band_sharp hE hj hp hg.le j) i)

end Kondo
