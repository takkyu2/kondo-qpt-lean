module

public import Kondo.TableMotion
public import Kondo.GasTelescoping

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {V : Type} [Fintype V] {n : ℕ} {dt : ℝ}

abbrev Slot (V : Type) (n : ℕ) := Fin n × V
def siteList (V : Type) [Fintype V] : List V := (univ : Finset V).toList

def ticks (V : Type) [Fintype V] (n : ℕ) : List (Slot V n) :=
  (List.finRange n).flatMap fun k => (siteList V).map (Prod.mk k)

def clock (dt : ℝ) (x : Slot V n) := (x.1.val:ℝ)*dt

theorem tick_order (V : Type) [Fintype V] (n : ℕ) (h : 0 < dt) :
    (ticks V n).Pairwise (earlier Prod.snd (clock dt)) := by
  rw [ticks,List.pairwise_flatMap]
  constructor
  · intro k _
    rw [List.pairwise_map]
    have hd : (siteList V).Nodup := nodup_toList _
    exact hd.imp fun {a b} hab => Or.inr ⟨rfl,hab⟩
  have hh : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa
  refine hh.imp ?_
  intro k l hk x hx y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  exact Or.inl (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hk) h)

theorem tick_surface (V : Type) [Fintype V] (n : ℕ) : Surface (ticks V n) := by
  constructor
  · have hh := tick_order V n (dt := 1) one_pos
    exact hh.imp fun {x y} he e => by
      subst y
      exact he.elim (lt_irrefl _) fun h => h.2 rfl
  rintro ⟨k,i⟩
  simp [ticks,siteList]

theorem slot_size (n : ℕ) (i : V) :
    (slots (Prod.snd : Slot V n → V) i).card = n := by
  have he : slots (Prod.snd : Slot V n → V) i = univ ×ˢ ({i} : Finset V) := by
    ext ⟨k,j⟩
    simp [eq_comm]
  rw [he,card_product,card_singleton,mul_one,card_univ,Fintype.card_fin]

end Gas

end Kondo
