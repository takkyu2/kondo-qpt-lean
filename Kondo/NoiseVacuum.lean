module

public import Kondo.NoiseTri
public import Kondo.NoisePerm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick

variable {I J D V : Type} {C : I → I → ℝ} {G H : List I → ℝ}
  {p : J → I} {a : J → ℝ} {K : J → J → ℝ} {W : List J}
  {r s b m t : ℝ}

open Fold

variable [Fintype V] {q : I → ℕ} (h : Tri V C q b)

theorem Tri.vacuum (A : List I) (ha : A.Pairwise (fun i j => q i ≤ q j)) :
    (h.eval A) (nullBits V) = pf C A := by
  induction A using (measure (fun w : List I => w.length)).wf.induction with
  | _ A ih =>
    cases A with
    | nil => simp [eval]
    | cons i W =>
      obtain ⟨hi,hw⟩ := List.pairwise_cons.mp ha
      rw [h.cons,op,add_mulVec,Pi.add_apply,field_vac,add_zero,h.contract i W hi,pf_cons]
      have he := map_cut (LinearMap.proj (nullBits V) : (Bits V → ℝ) →ₗ[ℝ] ℝ) C i W h.eval
      rw [LinearMap.proj_apply] at he
      rw [he]
      exact cut_sublist fun w hw' hl =>
        ih w (show w.length < (i::W).length by simp;omega) (hw.sublist hw')

theorem Tri.size_eval (A : List I) : size (h.eval A) ≤ (b+b)^A.length := by
  induction A with
  | nil =>
    apply le_of_sq_le_sq _ (by simp)
    simp [eval,size_sq,Pi.single_apply]
  | cons i A ih =>
    rw [h.cons,List.length_cons,pow_succ']
    exact ((h.cap i).2 _).trans (mul_le_mul_of_nonneg_left ih (h.cap i).1)

include h in
theorem Tri.bound (hc : ∀ x y, C y x = -C x y) (A : List I) : |pf C A| ≤ (b+b)^A.length := by
  refine sorted_bound hc q (fun W hw => ?_) A
  rw [← h.vacuum W hw]
  refine le_trans ?_ (h.size_eval W)
  apply le_of_sq_le_sq _ (nonneg _)
  rw [sq_abs,size_sq]
  exact single_le_sum (f := fun v => h.eval W v ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)

end Noise

end Kondo
