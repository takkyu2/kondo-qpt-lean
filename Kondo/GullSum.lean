module

public import Kondo.GullResult
public import Kondo.ShoalResult

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gull

open Real

variable {h l n m k i j z : ℕ} {a b c d p r t w x y u v : ℝ}

variable {I : Type} [Fintype I] {p r τ f : I → ℝ}

theorem sum_tail (h : Shoal.Estimates p r τ) :
    ∑ i, tail (τ i)*r i ≤
      (1.13*(5/(6*41))+2.16*(5/(6*501))+2.1*(5/(6*2049))+
       5.35*(5/(6*5401))+11.6*(5/(6*18433))+174*(5/(6*73729)))*Fintype.card I := by
  have h1 := h.even 10 (by decide) (by decide)
  have h2 := h.even 125 (by decide) (by decide)
  have h3 := h.even 512 (by decide) (by decide)
  have h4 := h.even 1350 (by decide) (by decide)
  have h5 := h.even 4608 (by decide) (by decide)
  have h6 := h.even 18432 (by decide) (by decide)
  simp only [tail,add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum]
  norm_num only [Nat.cast_ofNat] at h1 h2 h3 h4 h5 h6
  linarith only [h1,h2,h3,h4,h5,h6]

theorem sum_all (h : Shoal.Estimates p r τ) :
    (∑ i, (main (p i)+(link (p i)+tail (τ i))*r i)) ≤ 0.31231*Fintype.card I := by
  have hh := sum_tail h
  simp only [main,link,add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum,
    h.mean,h.half,sum_const,card_univ,nsmul_eq_mul]
  linarith only [h.second,h.third,h.first,hh,show 0 ≤ (Fintype.card I:ℝ) by positivity]

theorem average (h : Shoal.Estimates (fun i => 1-f i) r τ)
    (hz : ∀ i, Zone (f i) (τ i)) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    (∑ i, √(r i)*cost (f i)) ≤ 0.31231*Fintype.card I :=
  le_trans (sum_le_sum (fun i _ => pointwise (hz i) (abs_le.mp (h.bound i)).1
    (hr i).1 (hr i).2)) (sum_all h)

end Gull

end Kondo
