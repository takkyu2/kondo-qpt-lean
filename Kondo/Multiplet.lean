module

public import Kondo.Invariance
public import Kondo.Orbit

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {I J : Pattern V} {x q : ℝ}

theorem overlay_modes {a : Tag} (ha : a ≠ 0) (hd : Disjoint (active I) (active J)) :
    (modes (overlay I J) a).card = (modes I a).card + (modes J a).card := by
  have he : modes (overlay I J) a = modes I a ∪ modes J a := by
    ext i
    simp only [mem_modes,mem_union,overlay]
    rcases disj_iff.mp hd i with hi | hi
    · simp [hi,Ne.symm ha]
    · by_cases hh : I i = 0 <;> simp [hi,hh,Ne.symm ha]
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro i hi hj
  have h₁ := (mem_modes _ _ _).mp hi
  have h₂ := (mem_modes _ _ _).mp hj
  simpa [h₁,h₂,ha] using disj_iff.mp hd i

def weight (x q : ℝ) (I : Pattern V) : ℝ := x ^ tCount I * q ^ qCount I

def rate (x q : ℝ) (a : Tag) := if a = 1 then x else if a = 2 then q else 1

theorem weight_factor (V : Type) [Fintype V] (hx : 0 < x) (hq : 0 < q) :
    Factor (weight (V := V) x q) := by
  refine ⟨fun I => by unfold weight; positivity,by simp [weight],?_⟩
  intro I J hd
  rw [weight,weight,weight,tCount,qCount,overlay_modes (by decide : (1:Tag) ≠ 0) hd,
    overlay_modes (by decide : (2:Tag) ≠ 0) hd,pow_add,pow_add,mul_mul_mul_comm]
  rfl

theorem weight_prod (x q : ℝ) (I : Pattern V) : weight x q I = ∏ i, rate x q (I i) := by
  have ht (i : V) : rate x q (I i) =
      (if I i = 1 then x else 1) * (if I i = 2 then q else 1) := by
    unfold rate
    by_cases h : I i = 1 <;> simp [h]
  simp only [ht,prod_mul_distrib,← Finset.prod_filter,prod_const,weight,tCount,qCount,modes]

theorem weight_move (x q : ℝ) (σ : Equiv.Perm V) (I : Pattern V) :
    weight x q (move σ I) = weight x q I := by simp [weight]

def units (a : Tag) := 4/3 * fee a

theorem units_nn (a : Tag) : 0 ≤ units a :=
  mul_nonneg (by norm_num) (fee_nn a)

theorem units_ge {a : Tag} (ha : a ≠ 0) : 1 ≤ units a := by
  fin_cases a <;> norm_num [units,fee] at *

theorem units_miss {a : Tag} (ha : a = 0) : units a = 0 := by
  simp [units,fee,ha]

def amount (w : Pattern V → ℝ) (C : Table V) (I : Pattern V) := w I * vacNorm (C I)

def incident (w : Pattern V → ℝ) (C : Table V) (i : V) :=
  ∑ I, units (I i) * amount w C I

def shared (w : Pattern V → ℝ) (C : Table V) (i j : V) :=
  ∑ I ∈ hits j univ, units (I i) * amount w C I

def singleEnd (w : Pattern V → ℝ) (C : Table V) (i j : V) :=
  ∑ I ∈ avoids j univ, units (I i) * amount w C I

variable {w : Pattern V → ℝ} {C D : Table V} {o : V → ℕ} {K : V → V → ℝ}

theorem amount_nn (hw : Factor w) (C : Table V) (I : Pattern V) :
    0 ≤ amount w C I := mul_nonneg (hw.nn I) (vnorm_nn _)

theorem amount_add (hw : Factor w) (C D : Table V) (I : Pattern V) :
    amount w (C+D) I ≤ amount w C I + amount w D I := by
  rw [amount,amount,amount,Pi.add_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (vnorm_add _ _) (hw.nn _)

theorem amount_scale (w : Pattern V → ℝ) (t : ℝ) (C : Table V) (I : Pattern V) :
    amount w (t • C) I = |t| * amount w C I := by
  rw [amount,amount,Pi.smul_apply,vnorm_smul,mul_left_comm]

theorem amount_move (ho : Function.Injective o) (h : Invariant o K C) (f : Motion K)
    (I : Pattern V) :
    amount (weight x q) C (move f.site I) = amount (weight x q) C I := by
  rw [amount,amount,weight_move,h.size ho]

end Kondo
