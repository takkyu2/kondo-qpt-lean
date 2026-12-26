module

public import Kondo.WindowWeights

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Window

open Kondo.Cubic DOS Real Routes CWalk
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ} {u w f : Cube m → ℝ}

set_option maxHeartbeats 1200000 in
theorem polyProduct0 (ha : -1/2 ≤ x) (hb : x ≤ -1/8) :
    0 < 2*scale x*budget x - (1+2.1*x+0.0523*scale x)^2 := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : 2*scale x*budget x - (1+2.1*x+0.0523*scale x)^2 =
      71863614136064/1601806640625 * (x - (-1/2))^0 * ((-1/8) - x)^8 +
      6096322328512544/8009033203125 * (x - (-1/2))^1 * ((-1/8) - x)^7 +
      119359621890145031/40045166015625 * (x - (-1/2))^2 * ((-1/8) - x)^6 +
      82805147918300119/16018066406250 * (x - (-1/2))^3 * ((-1/8) - x)^5 +
      3057524163129885401/640722656250000 * (x - (-1/2))^4 * ((-1/8) - x)^4 +
      1601835881719977223/640722656250000 * (x - (-1/2))^5 * ((-1/8) - x)^3 +
      7738551878640582809/10251562500000000 * (x - (-1/2))^6 * ((-1/8) - x)^2 +
      2695083022011169643/20503125000000000 * (x - (-1/2))^7 * ((-1/8) - x)^1 +
      1994939842346690711/164025000000000000 * (x - (-1/2))^8 * ((-1/8) - x)^0 := by
    unfold scale budget regular
    ring
  rw [he]
  rcases ha.eq_or_lt with he|he
  · rw [← he]
    norm_num
  have h₃ := sub_pos.mpr he
  positivity

set_option maxHeartbeats 1200000 in
theorem polyProduct1 (ha : -1/8 ≤ x) (hb : x ≤ 1/4) :
    0 < 2*scale x*budget x - (1+2.1*x+0.0523*scale x)^2 := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : 2*scale x*budget x - (1+2.1*x+0.0523*scale x)^2 =
      1994939842346690711/164025000000000000 * (x - (-1/8))^0 * ((1/4) - x)^8 +
      1294796662682211779/20503125000000000 * (x - (-1/8))^1 * ((1/4) - x)^7 +
      567509924197846057/2050312500000000 * (x - (-1/8))^2 * ((1/4) - x)^6 +
      4949038548702786521/5125781250000000 * (x - (-1/8))^3 * ((1/4) - x)^5 +
      9636962068010689513/5125781250000000 * (x - (-1/8))^4 * ((1/4) - x)^4 +
      504278766858073537/256289062500000 * (x - (-1/8))^5 * ((1/4) - x)^3 +
      716341441170378329/640722656250000 * (x - (-1/8))^6 * ((1/4) - x)^2 +
      104980650689878943/320361328125000 * (x - (-1/8))^7 * ((1/4) - x)^1 +
      25156004108901119/640722656250000 * (x - (-1/8))^8 * ((1/4) - x)^0 := by
    unfold scale budget regular
    ring
  rw [he]
  rcases ha.eq_or_lt with he|he
  · rw [← he]
    norm_num
  have h₃ := sub_pos.mpr he
  positivity

set_option maxHeartbeats 1200000 in
theorem polyProduct2 (ha : 1/4 ≤ x) (hb : x ≤ 1) :
    0 < 2*scale x*budget x - (1+2.1*x+0.0523*scale x)^2 := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : 2*scale x*budget x - (1+2.1*x+0.0523*scale x)^2 =
      25156004108901119/164025000000000000 * (x - (1/4))^0 * ((1) - x)^8 +
      45955373963527771/41006250000000000 * (x - (1/4))^1 * ((1) - x)^7 +
      96576035543691023/41006250000000000 * (x - (1/4))^2 * ((1) - x)^6 +
      1261833736060781/1281445312500000 * (x - (1/4))^3 * ((1) - x)^5 +
      4862156252582467/1281445312500000 * (x - (1/4))^4 * ((1) - x)^4 +
      4576551736921/256289062500 * (x - (1/4))^5 * ((1) - x)^3 +
      568377171744787/32036132812500 * (x - (1/4))^6 * ((1) - x)^2 +
      3118428185512/1601806640625 * (x - (1/4))^7 * ((1) - x)^1 +
      346721187776/1601806640625 * (x - (1/4))^8 * ((1) - x)^0 := by
    unfold scale budget regular
    ring
  rw [he]
  rcases ha.eq_or_lt with he|he
  · rw [← he]
    norm_num
  have h₃ := sub_pos.mpr he
  positivity

end Window

end Kondo
