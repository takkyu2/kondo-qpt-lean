module

public import Kondo.TableSpin
public import Kondo.TableSource
public import Kondo.TableField

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {B σ : ℝ} {T : ℝ}
variable {η : V → ℝ} {g h dt : ℝ} {n : ℕ} {E : Levels (oneBody J)}
  {L : Slot V n → Slot V n → ℝ}


theorem estimate_grid (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (hn : 0 < n) (k : Range g B (rowStep T n) (1/T))
    (p : Split Prod.snd (onGrid E T n) B (band B g) (rowStep T n) (1/T))
    (hη : ∀ j, |η j| ≤ 1) (hh : 0 < h) (hhg : h ≤ g^3)
    (ha : trace (sliceOp o J η g T h n) ≠ 0)
    (hz : trace (sliceOp o J η g T 0 n) ≠ 0) (i : V) :
    |approxMean o J η g T h (packet (probe i)) n -
      approxMean o J η g T 0 (packet (probe i)) n| ≤ 4*h/g^3 := by
  obtain ⟨L,p,N,inst,⟨A⟩⟩ := p
  have h₀ := scalar_nonzero ho hj ht hn E L hz
  rw [null_field] at h₀
  have hb := k.difference p (exchange_small _ k.g0 k.step) hh hhg
    (field_small _ hη hh k.step) (standard_good _ (tick_surface V n))
    (standard_one _ _) (liftSpin A) (tick_surface V n)
    (scalar_nonzero ho hj ht hn E L ha) h₀ (probe_good _ _ i)
  rw [← null_field _ Prod.snd η (rowStep T n),mean_grid ho hj ht hn,mean_grid ho hj ht hn,
    vol,Finset.card_singleton,pow_one] at hb
  exact hb

end Gas

end Kondo
