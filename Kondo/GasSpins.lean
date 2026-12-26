module

public import Kondo.GasGrade

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

open Kondo.Wick

variable {X P I M : Type}

variable {V : Type} [Fintype X] {π : X → V}

structure Spins (π : X → V) where
  τ : V → Obs X
  norm : ∀ i b, |τ i b| ≤ 1
  empty : ∀ i b, (∀ x, π x = i → b x = none) → τ i b = 1
  local_at : ∀ i b c, (∀ x, π x = i → b x = c x) → τ i b = τ i c
  closed : ∀ i b, τ i b ≠ 0 → grade π i b = 0

def Supported (s : Spins π) (S : Finset V) (f : Obs X) :=
  ∀ i, i ∉ S → ∀ b, f b = s.τ i b * f (clear π i b)

structure Good (s : Spins π) (S : Finset V) (f : Obs X) : Prop where
  norm : ∀ b, |f b| ≤ 1
  local_at : Supported s S f

variable {s : Spins π} {S R : Finset V} {f : Obs X} {p : Tag}

theorem Supported.closed (h : Supported s S f) {i : V} (hi : i ∉ S) {b : Config X Mark}
    (hb : f b ≠ 0) : grade π i b = 0 := by
  apply s.closed
  intro hz
  exact hb (by rw [h i hi b,hz,zero_mul])

theorem Good.up (h : Good s S f) (hr : S ⊆ R) : Good s R f :=
  ⟨h.norm,fun i hi => h.local_at i fun hm => hi (hr hm)⟩

theorem Good.add (h : Good s S f) (x : X) (m : Mark) :
    Good s (insert (π x) S) (addAt x m f) where
  norm b := by
    rw [addAt_apply]
    split
    · exact h.norm _
    simp
  local_at i hi b := by
    have hix : π x ≠ i := by
      intro hx
      exact hi (hx ▸ mem_insert_self (π x) S)
    have hiS : i ∉ S := fun hm => hi (mem_insert_of_mem hm)
    have he := s.local_at i (Function.update b x (some m)) b (fun y hy =>
      Function.update_of_ne (show y ≠ x from fun hyx => hix (hyx ▸ hy)) _ _)
    have hb : clear π i b x = b x := by simp [clear,hix]
    rw [addAt_apply,addAt_apply,hb]
    split
    · rw [h.local_at i hiS,he,clear_update _ _ _ _ hix]
    rw [mul_zero]

theorem Good.add_mem (h : Good s S f) {x : X} (hx : π x ∈ S) (m : Mark) :
    Good s S (addAt x m f) := by simpa [insert_eq_of_mem hx] using h.add x m

theorem Charged.extend_zero {b : Config X Mark} {i : V} (h : totalTag π R b = p)
    (hi : i ∉ R → grade π i b = 0) : totalTag π (insert i R) b = p := by
  by_cases hm : i ∈ R
  · rwa [insert_eq_of_mem hm]
  rw [totalTag,sum_insert hm,hi hm,zero_add]
  exact h

end Gas

end Kondo
