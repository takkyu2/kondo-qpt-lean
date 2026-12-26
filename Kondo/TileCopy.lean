module

public import Kondo.TileWire
public import Kondo.TileExp
public import Kondo.TileOrder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

open Thermo

variable {V W D : Type} [Fintype V] [Fintype W] [Fintype D] {e : D × V ≃ W}
  {o p : V → ℕ} {J : V → V → ℝ} {η : V → ℝ} {A B : Op V}
  {g u h T : ℝ} {m n l : ℕ}

def hopping (e : D × V ≃ W) (J : V → V → ℝ) (x y : W) :=
  if (e.symm x).1 = (e.symm y).1 then J (e.symm x).2 (e.symm y).2 else 0

def label (e : D × V ≃ W) (η : V → ℝ) (x : W) := η (e.symm x).2

omit [Fintype V] [Fintype W] [Fintype D] in
theorem hop_eq (e : D × V ≃ W) (J : V → V → ℝ) (a b : D) (i j : V) :
    hopping e J (e (a,i)) (e (b,j)) = if a=b then J i j else 0 := by simp [hopping]

omit [Fintype V] [Fintype W] [Fintype D] in
theorem hop_symm (e : D × V ≃ W) (hj : ∀ i j, J i j = J j i) (x y : W) :
    hopping e J x y = hopping e J y x := by
  simp only [hopping,hj (e.symm x).2 (e.symm y).2,eq_comm (a:=(e.symm x).1)]

theorem sum_over {G : Type} [AddCommMonoid G] (e : D × V ≃ W) (f : W → G) :
    ∑ i, f i = ∑ d, ∑ j, f (e (d,j)) := by rw [← Equiv.sum_comp e f,Fintype.sum_prod_type]

theorem kinetic_split (e : D × V ≃ W) (J : V → V → ℝ) :
    kinetic (rank e) (hopping e J) = ∑ d, lift e d (kinetic (ordering V) J) := by
  rw [kinetic,sum_over e]
  simp only [kinetic,map_neg,map_sum,map_smul,sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun d _ => sum_congr rfl fun i _ => ?_
  rw [sum_over e,sum_eq_single d]
  · simp only [hop_eq,↓reduceIte,wire_pair]
  · intro b _ hb
    simp [hop_eq,Ne.symm hb]
  simp

theorem full_split (e : D × V ≃ W) (J : V → V → ℝ) (η : V → ℝ) (g u h : ℝ) :
    H (rank e) (hopping e J) g u - h • M (label e η) =
      ∑ d, lift e d (H (ordering V) J g u - h • M η) := by
  simp only [H,kinetic_split,map_sub,map_add,map_smul,map_sum,M,site,sum_sub_distrib,
    sum_add_distrib,← Finset.smul_sum]
  congr 2
  · exact sum_over e _
  rw [sum_over e]
  simp [label]

theorem copied (e : D × V ≃ W) (J : V → V → ℝ) (η : V → ℝ) (g u T h : ℝ) :
    free (H (ordering W) (hopping e J) g u - h • M (label e η)) T =
      (Fintype.card D:ℝ)*free (H (ordering V) J g u - h • M η) T := by
  rw [rewire (ordering_injective _) (rank_injective e),full_split,repeated]

end Tiling

end Kondo
