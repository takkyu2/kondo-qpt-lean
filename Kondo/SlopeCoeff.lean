module

public import Kondo.LegPrice

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

open Kondo.Flow Resp

variable {U : Matrix V V ℝ} {e y : V → ℝ} {m t : ℝ}

open Real

variable {a b d : ℝ} {x : V}

variable {η : V → ℝ}

variable {ℓ v : ℝ} {K : V → V → ℝ}

def err (g ℓ s : ℝ) :=
  (0.00002*g^2 + 0.00104*g*s + 0.025*s^2)*ℓ^2

def raw (g ℓ s : ℝ) :=
  (g/20+0.4375*s) * ((g/20)/2+(0.519*s+0.001*g)) / 2 * (0.423*ℓ) +
    ((0.519*s+0.001*g)*(0.4375*s))*(0.080*ℓ^2) +
    s*1.415*((0.012*g+0.141*s)*ℓ)*0.372 + s/4*(0.015*g*ℓ)

theorem Small.expand (h : Small g ℓ) (hs : 0 ≤ s) : raw g ℓ s ≤ err g ℓ s := by
  have hg := h.pos
  have hl := h.nonneg
  have hx : 18*ℓ ≤ ℓ^2 := by nlinarith only [h.low,hl]
  unfold raw err
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg g),
    mul_le_mul_of_nonneg_right hx (sq_nonneg s),
    mul_le_mul_of_nonneg_right hx (mul_nonneg hg.le hs),
    sq_nonneg (g*ℓ),sq_nonneg (s*ℓ),mul_nonneg (mul_nonneg hg.le hs) (sq_nonneg ℓ)]

theorem WeakBox.loss (h : WeakBox J g ℓ) (hs : 0 ≤ s) (i : V) :
    lossR J (g/20) (0.4375*s) (0.519*s+0.001*g) i ≤
      (g/20+0.4375*s) * ((g/20)/2+(0.519*s+0.001*g)) / 2 * (0.423*ℓ) +
      ((0.519*s+0.001*g)*(0.4375*s))*(0.080*ℓ^2) := by
  have hg := h.pos
  simp only [lossR,lowLoss,Nat.cast_ofNat]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.col i) (by positivity))
    (mul_le_mul_of_nonneg_left (h.tail i) (by positivity))

theorem WeakBox.full (h : WeakBox J g ℓ) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hs : 0 ≤ s)
    (hr : r ≤ (0.012*g+0.141*s)*ℓ) (i : V)
    (hm : v ≤ 0.015*g*ℓ) :
    lossR J (g/20) (0.4375*s) (0.519*s+0.001*g) i +
      s*√2*r*kernelNorm J (g/20) i + s/4*v ≤ err g ℓ s := by
  have hg := h.pos
  have hl := h.nonneg
  have hk : 0 ≤ kernelNorm J (g/20) i :=
    sum_nonneg fun y _ => (cutoff_kernel hj hp h.mid.1).2.1 y i
  have ht : √2 ≤ 1.415 := by rw [Real.sqrt_le_iff]; norm_num
  refine le_trans ?_ (h.expand hs)
  refine add_le_add (add_le_add (h.loss hs i) ?_)
    (mul_le_mul_of_nonneg_left hm (by positivity))
  apply mul_le_mul _ (h.ker i) hk (by positivity)
  exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ s*√2)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hs) (by positivity))

end DOS

end Kondo
