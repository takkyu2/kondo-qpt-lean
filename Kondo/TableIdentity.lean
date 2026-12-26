module

public import Kondo.TableThermal
public import Kondo.TableSum

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ}
variable {η : V → ℝ} {g h dt : ℝ} {n : ℕ} {E : Levels (oneBody J)}
  {L : Slot V n → Slot V n → ℝ}


def onGrid (E : Levels (oneBody J)) (T : ℝ) (n : ℕ) :=
  freeGrid (Prod.snd : Slot V n → V) (clock (rowStep T n)) E T

theorem step_pos (ht : 0 < T) (hn : 0 < n) : 0 < rowStep T n := by
  unfold rowStep
  positivity

theorem step_exact (T : ℝ) (hn : 0 < n) : (n:ℝ) * rowStep T n = 1/T := by
  unfold rowStep
  have : (n:ℝ) ≠ 0 := by positivity
  field_simp

theorem scalar_grid (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (hn : 0 < n) (E : Levels (oneBody J)) (η : V → ℝ) (g h : ℝ)
    (L : Slot V n → Slot V n → ℝ) (U : V → Mono) :
    scalar (ticks V n) (exchangeAmp _ g (rowStep T n)) (fieldAmp Prod.snd η h (rowStep T n))
      (onGrid E T n) L (history Prod.snd (ticks V n) U) =
      trace (sliceOp o J η g T h n * packet U) / trace (heat (kinetic o J) T) := by
  have hw : Ordered Prod.snd (clock (rowStep T n)) (ticks V n) [] := by
    constructor <;> simp
  have e := table_eq (G := exchangeAmp _ g (rowStep T n))
    (φ := fieldAmp Prod.snd η h (rowStep T n)) ho hj ht E L U
    (tick_order _ _ (step_pos ht hn)) (tick_surface _ _).1 hw
  rw [product_factors] at e
  have he := time_product (kinetic o J) (piece η g h (rowStep T n)) (rowStep T n) n
  rw [step_exact T hn,← neg_div] at he
  simpa only [scalar,onGrid,List.map_nil,evalWord,Wick.product_nil,gibbs,partitionQ,
    LinearMap.coe_mk,AddHom.coe_mk,selectQ,Bool.false_eq_true,↓reduceIte,one_mul,mul_one,
    heat,← mul_assoc,he,sliceOp,matrixProduct] using e

end Gas

end Kondo
