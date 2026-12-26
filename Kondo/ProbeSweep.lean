module

public import Kondo.ProbeSigns

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Probe

open Kondo.Flow Polymer

variable {V I : Type} [Fintype V] {A B C D S X P H' : Op V}
  {a b t d k q : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

variable {G : I → Gate V} {F : I → Op V} {s : Finset I}

theorem sweep (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    (G i).fixes (F j) ∧ (G i).fixes ((G j).net A (F j)))
    (hp : ∀ i ∈ s, (G i).fixes P)
    (hw : ∀ w, Below (P+signed F s w) A) :
    Below (P + ∑ i ∈ s, (G i).net A (F i)) A := by
  induction s using Finset.induction_on generalizing P with
  | empty => simpa [signed] using hw (fun _ => true)
  | @insert i s hi ih =>
    have hi' (j) (hj : j ∈ s) : j ≠ i := by rintro rfl; contradiction
    have he (j) (hj : j ∈ s) : j ∈ insert i s := mem_insert_of_mem hj
    have hn := mem_insert_self i s
    rw [sum_insert hi,← add_assoc]
    refine ih (fun j hj k hk => h j (he j hj) k (he k hk))
      (fun j hj => (hp j (he j hj)).add (h j (he j hj) i hn (hi' j hj)).2) ?_
    intro w
    have hq (r : Bool) := hw (Function.update w i r)
    have hpos := hq true
    have hneg := hq false
    rw [tagged _ _ hi,show sign true = 1 by rfl,one_smul,add_comm (F i),← add_assoc] at hpos
    rw [tagged _ _ hi,show sign false = -1 by rfl,neg_one_smul,add_comm (-(F i)),
      ← add_assoc,← sub_eq_add_neg] at hneg
    rw [add_right_comm]
    exact (G i).cell ((hp i hn).add (Gate.fixes.sum fun j hj =>
      (h i hn j (he j hj) (hi' j hj).symm).1.scale (sign (w j)))) hpos hneg

theorem integrate (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    (G i).fixes (F j) ∧ (G i).fixes ((G j).net A (F j)))
    (hw : ∀ w, Below (signed F s w) A) (hω : State ω) :
    (∑ i ∈ s, ω ((G i).net A (F i))) ≤ ω A := by
  have h' := sweep (P := 0) h (fun _ _ => ⟨Commute.zero_right _,Commute.zero_right _⟩)
    (fun w => by rw [zero_add]; exact hw w)
  rw [zero_add] at h'
  rw [← map_sum]
  exact evaluate h' hω

end Probe

end Kondo
