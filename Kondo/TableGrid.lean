module

public import Kondo.TableTrace
public import Kondo.GasMix

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {X V : Type} [Fintype V] {π : X → V} {τ : X → ℝ}
  {o : V → ℕ} {J : V → V → ℝ} {T : ℝ} {z : List X} {W : List (Field X)} {x : X}
  {E : Levels (oneBody J)} {L : X → X → ℝ}

def stamp (π : X → V) (τ : X → ℝ) (e : Field X) : Wick.Leg V :=
  (e.1,τ e.2.1,π e.2.1,e.2.2)

def freeGrid (π : X → V) (τ : X → ℝ) (E : Levels (oneBody J)) (T : ℝ) (x y : X) :=
  ∑ k, E.U (π x) k * E.U (π y) k * Real.exp ((τ y-τ x) * E.e k) *
    (if τ y < τ x then fermi T (-E.e k) else -fermi T (E.e k))

def evalWord (o : V → ℕ) (J : V → V → ℝ) (π : X → V) (τ : X → ℝ)
    (W : List (Field X)) := Wick.product (Wick.timed o J) (W.map (stamp π τ))

theorem stamped (π : X → V) (τ : X → ℝ) (E : Levels (oneBody J)) (T : ℝ)
    (x y : Field X) :
    Wick.pairing (Wick.green E T) (stamp π τ x) (stamp π τ y) =
    kernel (freeGrid π τ E T) x y := by rfl

theorem grid_pf (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (E : Levels (oneBody J)) (L : X → X → ℝ)
    (hw : (-1:ℝ)^W.length = 1) (hp : (W.map (stamp π τ)).Pairwise Wick.InOrder) :
    Wick.pf (mixed (freeGrid π τ E T) L) (W.map whole) =
      gibbs (kinetic o J) T false (evalWord o J π τ W) := by
  rw [evalWord,Wick.physical_pf E ho hj ht _ (by simpa using hw) hp,
    Wick.pf_map _ _ _ (mixed_whole _ _),Wick.pf_map _ _ _ (stamped π τ E T)]

def earlier (π : X → V) (τ : X → ℝ) (x y : X) :=
  τ x < τ y ∨ (τ x = τ y ∧ π x ≠ π y)

structure Ordered (π : X → V) (τ : X → ℝ) (z : List X) (W : List (Field X)) : Prop where
  even : (-1:ℝ)^W.length = 1
  order : (W.map (stamp π τ)).Pairwise Wick.InOrder
  before : ∀ e ∈ W, ∀ x ∈ z, earlier π τ e.2.1 x

omit [Fintype V]

theorem Ordered.tail (h : Ordered π τ (x::z) W) : Ordered π τ z W :=
  ⟨h.even,h.order,fun _ he _ hy => h.before _ he _ (List.mem_cons_of_mem _ hy)⟩

theorem stamp_before (o s : Bool) {e : Field X} (h : earlier π τ e.2.1 x) :
    Wick.InOrder (stamp π τ (o,x,s)) (stamp π τ e) :=
  h.elim (fun he => Or.inl (Or.inl he)) (fun he => Or.inr ⟨he.1.symm,Ne.symm he.2⟩)

theorem Ordered.pair (h : Ordered π τ (x::z) W) (hz : (x::z).Pairwise (earlier π τ))
    (s t : Bool) : Ordered π τ z ((true,x,s)::(false,x,t)::W) where
  even := by rw [List.length_cons,List.length_cons,pow_succ,pow_succ,h.even];norm_num
  order := by
    rw [List.map_cons,List.map_cons,List.pairwise_cons,List.pairwise_cons]
    have hb (o b : Bool) : ∀ e ∈ W.map (stamp π τ), Wick.InOrder (stamp π τ (o,x,b)) e := by
      intro e he
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
      exact stamp_before o b (h.before w hw x List.mem_cons_self)
    exact ⟨List.forall_mem_cons.mpr ⟨Or.inl (Or.inr ⟨rfl,Or.inl rfl⟩),hb true s⟩,
      hb false t,h.order⟩
  before := by
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl|rfl|he
    · exact (List.pairwise_cons.mp hz).1
    · exact (List.pairwise_cons.mp hz).1
    exact h.tail.before e he

end Gas

end Kondo
