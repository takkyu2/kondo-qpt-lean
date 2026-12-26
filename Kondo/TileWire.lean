module

public import Kondo.TileLocal
public import Kondo.TileRank
public import Kondo.Twist
public import Kondo.CAR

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

theorem twist_pair (e : D × V ≃ W) (d : D) (i j : V) (x : Config W) :
    lead (rank e) (e (d,i)) x * lead (rank e) (e (d,j)) x =
      lead (ordering V) i (divide e x d) * lead (ordering V) j (divide e x d) := by
  unfold lead
  rw [← Finset.prod_mul_distrib,← Equiv.prod_comp e,Fintype.prod_prod_type,
    prod_eq_single d]
  · rw [← Finset.prod_mul_distrib]
    simp only [rank_eq,add_lt_add_iff_left]
    rfl
  · intro a _ ha
    apply prod_eq_one
    intro r _
    rcases lt_or_gt_of_ne ((ordering_injective D).ne ha) with h|h
    · simp only [rank_lt e r i h,rank_lt e r j h,↓reduceIte,local_parity_sq]
    simp only [(rank_lt e i r h).not_gt,(rank_lt e j r h).not_gt,↓reduceIte,mul_one]
  simp

theorem jw_pair (e : D × V ≃ W) (d : D) (i j : V) :
    jw (rank e) (e (d,i))*jw (rank e) (e (d,j)) =
      lift e d (jw (ordering V) i * jw (ordering V) j) := by
  simp only [jw,diagonal_mul_diagonal,lift_diagonal]
  exact congrArg diagonal (funext fun x => twist_pair e d i j x)

theorem wire_pair (e : D × V ≃ W) (d : D) (i j : V) (s : Bool) :
    (c (rank e) (e (d,i)) s)ᵀ * c (rank e) (e (d,j)) s =
      lift e d ((c (ordering V) i s)ᵀ * c (ordering V) j s) := by
  simp only [c,transpose_mul,jw_trans,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (jw (rank e) _),jw_pair,← Matrix.mul_assoc (jw (ordering V) _)]
  simp only [map_mul,lift_trans,site]

end Tiling

end Kondo
