module

public import Kondo.MeanLimit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

/-- Correlation of the two averages within cells, staggered by sublattice. -/
def honeyCell (W : Bool × ℤ × ℤ → Bool × ℤ × ℤ → ℝ) (x : ℤ × ℤ) : ℝ :=
  ∑ s : Bool, ∑ t : Bool, (honeySign (s,x) / ((2:ℕ):ℝ)) * (honeySign (t,0) / ((2:ℕ):ℝ)) * W (s,x) (t,0)

namespace Plane

abbrev Site := Bool × Pt

variable {D I : Type} [Fintype I]

def cov (W : D → D → ℝ) (f : I → ℝ) (p q : I → D) :=
  ∑ i, ∑ j, f i * f j * W (p i) (q j)

theorem cov_flip {W : D → D → ℝ} (h : SpinForm W) (f : I → ℝ) (p q : I → D) :
    cov W f p q = cov W f q p := by
  unfold cov
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (f j),h.2.1]

theorem cov_cs {W : D → D → ℝ} (h : SpinForm W) (f : I → ℝ) (p q : I → D) :
    2 * cov W f p q ≤ cov W f p p + cov W f q q := by
  have hp := h.2.2.2 (Bool × I) (fun x => if x.1 then p x.2 else q x.2)
    (fun x => if x.1 then f x.2 else -f x.2)
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,
    mul_neg,neg_mul,sum_add_distrib,sum_neg_distrib] at hp
  change 0 ≤ cov W f p p + -cov W f q p + -(cov W f p q + -cov W f q q) at hp
  rw [cov_flip h f q p] at hp
  linarith

variable {W : Site → Site → ℝ}

def Periodic (W : Site → Site → ℝ) : Prop :=
  ∀ x i j, W (honeyShift x i) (honeyShift x j) = W i j

theorem Periodic.diff (h : Periodic W) (s t : Bool) (x y : Pt) :
    W (s,x) (t,y) = W (s,x-y) (t,0) := by
  simpa [honeyShift,sub_eq_add_neg] using (h (-y) (s,x) (t,y)).symm

def weights (R : ℕ) (i : ↥(square R) × Bool) := honeySign (i.2,0) / 2

def points (R : ℕ) (x : Pt) (i : ↥(square R) × Bool) : Site := (i.2,x + i.1.val)

theorem cov_cell (h : Periodic W) (R : ℕ) (a b : Pt) :
    cov W (weights R) (points R a) (points R b) / (R:ℝ)^2 / (R:ℝ)^2 =
    smear R (honeyCell W) (a-b) := by
  have he (x y : Pt) (s t : Bool) :
      W (s,a+x) (t,b+y) = W (s,a-b+x-y) (t,0) := by
    rw [h.diff,show a+x-(b+y) = a-b+x-y by abel]
  simp only [cov,Fintype.sum_prod_type,points,weights,he,smear,meanSq,← Finset.sum_div]
  congr 2
  rw [← Finset.sum_attach (square R)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm,← Finset.sum_attach (square R)]
  rfl

theorem cell_bound (hw : SpinForm W) (x : Pt) : |honeyCell W x| ≤ 1/4 := by
  unfold honeyCell
  apply (abs_sum_le_sum_abs _ _).trans
  have ht (s : Bool) : |∑ t, honeySign (s,x) / 2 * (honeySign (t,0) / 2) *
      W (s,x) (t,0)| ≤ 1/8 := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _t : Bool, (1:ℝ)/16 := by
        refine sum_le_sum fun t _ => ?_
        rw [abs_mul,abs_mul]
        have hu := hw.2.2.1 (s,x) (t,0)
        cases t <;> cases s <;> norm_num [honeySign] at * <;> linarith
      _ = _ := by norm_num [Fintype.sum_bool]
  apply (sum_le_sum (s := univ) (fun s _ => ht s)).trans_eq
  norm_num [Fintype.sum_bool]

end Plane

end Kondo
