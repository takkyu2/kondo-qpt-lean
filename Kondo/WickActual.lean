module

public import Kondo.WickOrdered
public import Kondo.WickSlice
public import Kondo.WickFinite

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  (E : Levels (oneBody J)) {T : ℝ}

theorem ordered_pair (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) {x y : Leg V} (h : Before x y) :
    gibbs (kinetic o J) T false (timed o J x * timed o J y) =
      pairing (green E T) x y := by
  obtain ⟨L⟩ := Levels.exists_of_symm (kinetic_trans o J hj)
  have hz : gibbs (kinetic o J) T false 1 = 1 := by rw [L.grand_eq ht]; exact (L.state T).1
  rw [timed_trace E ho hj ht,charge_pair E ho hj T h,map_smul,hz,smul_eq_mul,mul_one]

def covariance (o : V → ℕ) (J : V → V → ℝ) (T : ℝ) (x y : Point V) : ℝ :=
  let A := kinetic o J
  let X := Slab.motion A (c o x.2.1 x.2.2) x.1
  let Y := Slab.motion A (c o y.2.1 y.2.2)ᵀ y.1
  if y.1 < x.1 then gibbs A T false (X*Y) else -gibbs A T false (Y*X)

theorem covariance_eq (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) : covariance o J T = green E T := by
  funext x y
  unfold covariance
  dsimp only
  split
  · rename_i h
    simpa [timed,orient,pairing] using ordered_pair E ho hj ht (x := (false,x)) (y := (true,y)) (Or.inl h)
  rename_i h
  have hh : Before (true,y) (false,x) := (le_of_not_gt h).lt_or_eq.imp_right fun e =>
    ⟨e.symm,Or.inl rfl⟩
  apply neg_eq_iff_eq_neg.mpr
  simpa [timed,orient,pairing] using ordered_pair E ho hj ht hh

theorem occupation (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (x y : V × Bool) :
    -gibbs (kinetic o J) T false ((c o y.1 y.2)ᵀ * c o x.1 x.2) = slice E T x y := by
  rw [slice,← covariance_eq E ho hj ht]
  simp [covariance,Slab.motion]

end Wick

end Kondo
