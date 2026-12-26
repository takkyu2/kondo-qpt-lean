module

public import Kondo.HopCap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I V : Type} [Fintype V] {C : I → I → ℝ}
  {b d r a t : ℝ} {x y : I} {A B W : List I} {G : List I → ℝ}

abbrev Family (I V : Type) := List I → V → ℝ

/-- A finite CAR representation of a real skew covariance. The two
families need not be transposes of one another. -/
structure Frame (V : Type) [Fintype V] (C : I → I → ℝ) (b : ℝ) where
  vac : V
  P : Matrix V V ℝ
  D : I → Matrix V V ℝ
  B : I → Matrix V V ℝ
  pos : 0 ≤ b
  skew : ∀ x y, C y x = -C x y
  pd : ∀ y, D y * P = -(P * D y)
  pb : ∀ x, P * B x = -(B x * P)
  dd : ∀ y x, D y * D x = -(D x * D y)
  db : ∀ y x, D y * B x = C x y • 1 - B x * D y
  p0 : P *ᵥ (Pi.single vac (1:ℝ)) = Pi.single vac 1
  d0 : ∀ x, D x *ᵥ (Pi.single vac (1:ℝ)) = 0
  b0 : ∀ x v, (B x *ᵥ v) vac = 0
  pc : Cap P 1
  dc : ∀ x, Cap (D x) b
  bc : ∀ x, Cap (B x) b

namespace Frame

variable (l : Frame V C b)

def act (M : Matrix V V ℝ) : Family I V →ₗ[ℝ] Family I V where
  toFun F w := M *ᵥ F w
  map_add' F G := by funext w; exact Matrix.mulVec_add _ _ _
  map_smul' t F := by funext w; simp [Matrix.mulVec_smul]

def put (l : Frame V C b) (x : I) : Family I V →ₗ[ℝ] Family I V where
  toFun F w := l.D x *ᵥ F w + l.P *ᵥ F (x::w)
  map_add' F G := by
    funext w
    simp only [Pi.add_apply,Matrix.mulVec_add]
    abel
  map_smul' t F := by
    funext w
    simp [Matrix.mulVec_smul,smul_add]

def push (l : Frame V C b) (A : List I) : Family I V →ₗ[ℝ] Family I V :=
  List.rec (motive := fun _ => Family I V →ₗ[ℝ] Family I V)
    LinearMap.id (fun x _ f => f.comp (l.put x)) A

end Frame

end Wick

end Kondo
