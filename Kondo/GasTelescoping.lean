module

public import Kondo.GasVacant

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
variable {s : Spins π} {S R B : Finset V} {f g : Obs X} {p : Tag} {i : V}

def slots (π : X → V) (i : V) := univ.filter (fun x => π x = i)

@[simp] theorem mem_slots (x : X) : x ∈ slots π i ↔ π x = i := by simp [slots]

/-- Telescope over a single site's time slots. The new test vanishes on
the empty history, and the first occupied slot is counted once. -/
theorem remove_slots (h : Good s S f) (hi : i ∈ S) (P : Obs X → Prop)
    (hP : P (difference s i f)) (hv : ∀ x g, P g → P (vacant x g))
    (L : Obs X →ₗ[ℝ] ℝ) (a : X → ℝ)
    (hu : ∀ x, π x = i → ∀ g, Good s S g → P g → |L (used x g)| ≤ a x) :
    |L f| ≤ |L (resetSite s i f)| + 2 * ∑ x ∈ slots π i, a x := by
  have aux (U : Finset X) (hU : U ⊆ slots π i) (g : Obs X) (hg : Good s S g) (hp : P g)
      (hz : ∀ b, (∀ x ∈ U, b x = none) → g b = 0) : |L g| ≤ ∑ x ∈ U, a x := by
    induction U using Finset.induction_on generalizing g with
    | empty =>
      have ht : g = 0 := funext fun b => hz b (by simp)
      simp [ht]
    | @insert x U hx ih =>
      have he := mem_slots x |>.mp (hU (mem_insert_self x U))
      have hr := ih (Subset.trans (subset_insert x U) hU) (vacant x g)
        (hg.vacant (he ▸ hi)) (hv x g hp) (by
          intro b hb
          unfold vacant
          split
          · exact hz b (by rw [forall_mem_insert]; exact ⟨by assumption,hb⟩)
          rfl)
      rw [sum_insert hx,← vacant_add_used x g,map_add,add_comm]
      exact (abs_add_le _ _).trans (add_le_add (hu x he g hg hp) hr)
  have hd := aux (slots π i) (Subset.refl _) (difference s i f) (h.difference i) hP (by
    intro b hb
    have hk : clear π i b = b := by
      funext x
      by_cases hx : π x = i
      · exact (clear_clean i b x hx).trans (hb x (by simpa using hx)).symm
      simp [clear,hx]
    have ht := s.empty i b (fun x hx => hb x (by simpa using hx))
    simp [difference,resetSite,hk,ht])
  have he : f = resetSite s i f + (2:ℝ) • difference s i f := by
    unfold difference
    rw [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,add_sub_cancel]
  conv_lhs => rw [he,map_add,map_smul,smul_eq_mul]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left hd (by norm_num)

end Gas

end Kondo
