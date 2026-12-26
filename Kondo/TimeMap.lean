module

public import Kondo.TimeOrder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Pulse Kondo.Flow MeasureTheory

variable {T : Type} [DecidableEq T] {o : T → ℕ} {S R : Finset T} {i : T}
variable {V : Type} [Fintype V] {C D : T → ℝ → Op V} {X : Op V}

theorem ordered_congr (o : T → ℕ) (S : Finset T) (h : ∀ i ∈ S, C i = D i) :
    ordered o C S = ordered o D S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have he : flux o C S = flux o D S := by
      funext x
      refine sum_congr rfl fun i hi => ?_
      rw [h i hi,ih _ (erase_ssubset hi) (fun j hj => h j (mem_erase.mp hj).2)]
    funext x
    rw [ordered_eq,ordered_eq,he]

theorem ordered_sum (o : T → ℕ) {W : Type} (A : Finset W)
    (F : W → T → ℝ → Op V) (hc : ∀ j, Continuous (C j))
    (hf : ∀ k, ∀ j, Continuous (F k j))
    (hi : i ∈ S) (h : ∀ k ∈ A, ∀ j ∈ S, j ≠ i → F k j = C j)
    (he : ∀ x, C i x = ∑ k ∈ A, F k i x) (s : ℝ) :
    ordered o C S s = ∑ k ∈ A, ordered o (F k) S s := by
  induction S using Finset.strongInductionOn generalizing s with
  | _ S ih =>
    have hd (x : ℝ) := HasDerivAt.fun_sum (u := A) (fun k _ => ordered_deriv (hf k) o S x)
    refine congrFun (end_unique (ordered_deriv hc o S) hd ?_ ?_) s
    · intro x
      rw [sum_neg_distrib,neg_inj]
      unfold flux
      rw [sum_comm (s := A)]
      refine sum_congr rfl fun j hj => ?_
      rw [← Finset.smul_sum]
      congr 1
      by_cases hx : j = i
      · subst j
        rw [he,Finset.sum_mul]
        refine sum_congr rfl fun k hk => ?_
        rw [ordered_congr (C := F k) (D := C) o _
          (fun r hr => h k hk r (mem_erase.mp hr).2 (mem_erase.mp hr).1)]
      · rw [ih _ (erase_ssubset hj) (mem_erase.mpr ⟨Ne.symm hx,hi⟩)
          (fun k hk r hr => h k hk r (mem_erase.mp hr).2) x,Finset.mul_sum]
        exact sum_congr rfl fun k hk => by rw [h k hk j hj hx]
    · simp [ne_empty_of_mem hi]

end Polymer

end Kondo
