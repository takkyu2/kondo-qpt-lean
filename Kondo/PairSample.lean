module

public import Kondo.PairStamp
public import Kondo.PairMatch

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pairing

open Plane

variable {L : ℕ} {g u a k ε : ℝ} {d : Axis}
  {I D V : Type} [Fintype I] [Fintype D] [Fintype V] {p : I → V} {q : D → V}

variable {p : Bool × I → Honey L} {q : D → Honey L}

theorem paired (he : ∀ s i, hop d (p (s,i)) = p (!s,i)) (α : I → ℝ) (x : Honey L) :
    bundle p α (hop d x) = bundle p α x := by
  have hh (s : Bool) (i : I) : p (s,i) = hop d x ↔ p (!s,i) = x := by
    rw [eq_comm,hop_inv,he]
  simp only [bundle,stamp,Fintype.sum_prod_type,Fintype.sum_bool,hh,Bool.not_true,Bool.not_false]
  rw [add_comm]

theorem size_bounds (α : I → ℝ) (β : D → ℝ) :
    ((Fintype.card (Bool × I):ℝ)+Fintype.card D ≤ size α β) ∧
    (2 * ∑ i, |α i|) ≤ size α β ∧ (∑ j, |β j|) ≤ size α β := by
  have h1 : 0 ≤ ∑ i, |α i| := by positivity
  have h2 : 0 ≤ ∑ j, |β j| := by positivity
  unfold size
  refine ⟨?_,?_,?_⟩ <;> linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Bool × I)),
    Nat.cast_nonneg (α := ℝ) (Fintype.card D)]

theorem sample (α : I → ℝ) (β : D → ℝ)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (he : ∀ s i, hop d (p (s,i)) = p (!s,i)) :
    Probe.Sample (honeyJ L) honeyColor (size α β) (univ.image p ∪ univ.image q)
      (arrow d (bundle p α)) (stamp q β) := by
  obtain ⟨h0,h1,h2⟩ := size_bounds α β
  have hm : (∑ x, |bundle p α x|) ≤ size α β :=
    (bundle_sum hp α abs abs_zero).trans_le h1
  refine ⟨?_,arrow_skew (paired he α),?_,?_,?_,?_,?_⟩
  · refine le_trans ?_ h0
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  · intro x
    unfold arrow
    split
    · rw [abs_mul,Mirror.abs_sign (honey_bip L).1,one_mul]
      exact (single_le_sum (f := fun i => |bundle p α i|) (fun _ _ => abs_nonneg _)
        (mem_univ x.1)).trans hm
    rw [abs_zero]; exact (size_pos _ _).le
  · intro x hx
    apply mem_union_left
    refine stamp_mem p (fun z => α z.2) ?_
    intro hn
    simp [arrow,bundle,hn] at hx
  · rwa [source]
  · exact fun i hi => by by_contra hn; exact hi (mem_union_right _ (stamp_mem _ _ hn))
  exact (stamp_apply hq β abs abs_zero).trans_le h2

end Pairing

end Kondo
