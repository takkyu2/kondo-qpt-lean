module

public import Kondo.WickClose

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I V : Type} [Fintype V] {C : I → I → ℝ} {K : Source I} {G : List I → ℝ}
  {r b : ℝ} {A : List I}

theorem Skew.tail (h : Skew G) (X : List I) : Skew (fun Y => G (X++Y)) := by
  intro A B R
  have h₁ := h X (A++B) R
  have h₂ := h X (B++A) R
  have h₃ := h A B (X++R)
  simp only [List.append_assoc,List.length_append,add_comm B.length A.length] at h₁ h₂ h₃ ⊢
  rw [h₁,h₂,h₃,mul_left_comm]

theorem Skew.nodup (h : Skew G) (hn : G A ≠ 0) : A.Nodup := by
  induction A generalizing G with
  | nil => simp
  | cons x A ih =>
    refine List.nodup_cons.mpr ⟨?_,ih (h.tail [x]) hn⟩
    intro hm
    obtain ⟨B,R,rfl⟩ := List.append_of_mem hm
    have h₁ := h [x] B (x::R)
    have h₂ := h.tail B [x] [x] R
    simp only [List.cons_append,List.nil_append,List.append_assoc,List.length_singleton,one_mul,pow_one,
      neg_one_mul] at h₁ h₂
    exact hn (h₁.trans (by rw [show G (B++x::x::R) = 0 by linarith,mul_zero]))

theorem Skew.finite [Fintype I] (h : Skew G) (hr : 0 < r) :
    ∃ a, 0 ≤ a ∧ Frame.Estimate G r a := by
  let D := Σ n : Fin (Fintype.card I + 1), Fin n.val → I
  let q : D → ℝ := fun p => |G (List.ofFn p.2)| / r^p.1.val
  have hq (p : D) : 0 ≤ q p := by unfold q; positivity
  have hp : 0 ≤ ∑ p, q p := sum_nonneg fun p _ => hq p
  refine ⟨_,hp,fun W => ?_⟩
  by_cases hz : G W = 0
  · rw [hz,abs_zero]; positivity
  let p : D := ⟨⟨W.length,Nat.lt_succ_of_le (h.nodup hz).length_le_card⟩,W.get⟩
  have ht := single_le_sum (f := q) (fun i _ => hq i) (mem_univ p)
  change |G (List.ofFn W.get)| / r^W.length ≤ _ at ht
  rwa [List.ofFn_get,div_le_iff₀ (by positivity)] at ht

theorem Frame.close [Fintype I] (l : Frame V C b) (h : Skew G) (he : Equation C K G)
    (hr : 0 < r) (hk : ∀ x, 2*b + fee K (b+r) x ≤ r/2) :
    Estimate G r |G []| := by
  obtain ⟨a,ha,hg⟩ := h.finite hr
  exact l.uniform h he hr.le hk ha hg

end Wick

end Kondo
