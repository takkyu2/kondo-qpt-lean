module

public import Kondo.QuartDifference
public import Kondo.QuartTable
public import Kondo.QuartLimit
public import Kondo.TableEstimate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ}
variable {η : V → ℝ} {g u h dt : ℝ} {n : ℕ} {E : Levels (oneBody J)}
  {L : Slot V n → Slot V n → ℝ}

theorem scalar_grid (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (hn : 0 < n) (E : Levels (oneBody J)) (η : V → ℝ) (g u h : ℝ)
    (L : Slot V n → Slot V n → ℝ) (U : V → Mono) :
    scalar (ticks V n) (exchangeAmp _ g (rowStep T n)) (fieldAmp Prod.snd η h (rowStep T n))
      (onGrid E T n) L (rowStep T n*u) (history Prod.snd (ticks V n) U) =
      trace (sliceOp o J η g u T h n * packet U) / trace (heat (kinetic o J) T) := by
  have hw : Ordered Prod.snd (clock (rowStep T n)) (ticks V n) [] := by
    constructor <;> simp
  have e := table (u := rowStep T n*u) (G := exchangeAmp _ g (rowStep T n))
    (φ := fieldAmp Prod.snd η h (rowStep T n)) ho hj ht E L U
    (tick_order _ _ (step_pos ht hn)) (tick_surface _ _).1 hw
  rw [product_factors _ _ _ _ _ _ _ ho] at e
  have he := time_product (kinetic o J) (piece η g u h (rowStep T n)) (rowStep T n) n
  rw [step_exact T hn,← neg_div] at he
  simpa only [scalar,onGrid,List.map_nil,evalWord,Wick.product_nil,gibbs,partitionQ,
    LinearMap.coe_mk,AddHom.coe_mk,selectQ,Bool.false_eq_true,↓reduceIte,one_mul,mul_one,
    heat,← mul_assoc,he,sliceOp,matrixProduct] using e

theorem scalar_nonzero (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (hn : 0 < n) (E : Levels (oneBody J)) (L : Slot V n → Slot V n → ℝ)
    (ha : trace (sliceOp o J η g u T h n) ≠ 0) :
    scalar (ticks V n) (exchangeAmp _ g (rowStep T n)) (fieldAmp Prod.snd η h (rowStep T n))
      (onGrid E T n) L (rowStep T n*u) (history Prod.snd (ticks V n) (emptyPacket V)) ≠ 0 := by
  rw [scalar_grid ho hj ht hn,packet_empty,mul_one]
  exact div_ne_zero ha (Thermo.positive (kinetic_trans o J hj) T).ne'

theorem mean_grid (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (hn : 0 < n) (E : Levels (oneBody J)) (η : V → ℝ) (g u h : ℝ)
    (L : Slot V n → Slot V n → ℝ) (U : V → Mono) :
    mean (ticks V n) (exchangeAmp _ g (rowStep T n)) (fieldAmp Prod.snd η h (rowStep T n))
      (onGrid E T n) L (rowStep T n*u) (history Prod.snd (ticks V n) (emptyPacket V))
      (history Prod.snd (ticks V n) U) = approxMean o J η g u T h (packet U) n := by
  rw [mean,scalar_grid ho hj ht hn,scalar_grid ho hj ht hn,packet_empty,mul_one,approxMean,
    div_div_div_cancel_right₀ (Thermo.positive (kinetic_trans o J hj) T).ne']

end Gas.Hub

end Kondo
