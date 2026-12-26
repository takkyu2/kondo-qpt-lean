module

public import Kondo.ThermoFree
public import Kondo.KronMap
public import Kondo.JointMin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Sectors

open Fold Choi Thermo

variable {V S E : Type} [Fintype V] [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E]
  {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {u T : ℝ}

abbrev Electron (V : Type) := Bits V × Bits V
abbrev Basis (V : Type) := Bits V × Electron V

def unpackM : ArrayM V ≃ₗ[ℝ] (Basis V → ℝ) where
  toFun X z := X z.1 z.2.1 z.2.2
  invFun v s := Matrix.of fun i j => v (s,i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def relabel (o : V → ℕ) (hp : ∀ i, η i * η i = 1) :
    (Config V → ℝ) ≃ₗ[ℝ] (Basis V → ℝ) :=
  (LinearEquiv.ofBijective (wave o η) ⟨wave_inj hp o,
    fun X => ⟨Fold.join o η X,wave_join hp o X⟩⟩).trans unpackM

def tile (s : S) (p : E) (x y : S × E → ℝ) (z : S × E) :=
  y (z.1,p) * x (s,z.2)

theorem tile_match (o : V → ℕ) (hp : ∀ i, η i * η i = 1)
    (s : Bits V) (p : Electron V) (v w x : Config V → ℝ) :
    relabel o hp x = tile s p (relabel o hp v) (relabel o hp w) ↔
      wave o η x = freeze s p.1 p.2 (wave o η v) (wave o η w) :=
  (unpackM.injective.eq_iff (a := wave o η x)
    (b := freeze s p.1 p.2 (wave o η v) (wave o η w)))

end Sectors

end Kondo
