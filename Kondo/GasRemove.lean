module

public import Kondo.GasCharge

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

theorem Charged.reset (h : Charged π R p f) (s : Spins π) (i : V) :
    Charged π (R.erase i) p (resetSite s i f) := by
  intro b hb
  have hc := h (clear π i b) (fun hz => hb (by rw [resetSite,hz,mul_zero]))
  rw [← hc,totalTag,totalTag]
  have he : ∑ j ∈ R.erase i, grade π j (clear π i b) = ∑ j ∈ R, grade π j (clear π i b) :=
    by
      by_cases hi : i ∈ R
      · rw [← sum_erase_add R _ hi,grade_clear,ite_eq_left rfl,add_zero]
      rw [erase_eq_of_notMem hi]
  rw [← he]
  exact sum_congr rfl fun j hj => by rw [grade_clear,ite_eq_right (mem_erase.mp hj).1]

theorem Charged.back (h : Charged π R p f) (s : Spins π) (i : V) :
    Charged π R p (resetSite s i f) := by
  intro b hb
  by_cases hi : i ∈ R
  · have he := h.reset s i b hb
    have hz := s.closed i b (fun hz => hb (by rw [resetSite,hz,zero_mul]))
    rw [totalTag,← sum_erase_add _ _ hi,hz,add_zero]
    exact he
  simpa [erase_eq_of_notMem hi] using h.reset s i b hb

def difference (s : Spins π) (i : V) (f : Obs X) : Obs X :=
  (1/2 : ℝ) • (f - resetSite s i f)

theorem Good.difference (h : Good s S f) (i : V) : Good s S (Gas.difference s i f) := by
  have hr := (h.resetSite i).up (erase_subset i S)
  constructor
  · intro b
    rw [Gas.difference,Pi.smul_apply,smul_eq_mul,abs_mul,Pi.sub_apply,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [abs_sub (f b) (Gas.resetSite s i f b),h.norm b,hr.norm b]
  intro j hj b
  simp only [Gas.difference,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  rw [h.local_at j hj b,hr.local_at j hj b]
  ring

theorem Charged.difference (h : Charged π R p f) (s : Spins π) (i : V) :
    Charged π R p (Gas.difference s i f) := by
  intro b hb
  by_cases hf : f b = 0
  · exact h.back s i b fun he => hb (by simp [Gas.difference,hf,he])
  exact h b hf

end Gas

end Kondo
