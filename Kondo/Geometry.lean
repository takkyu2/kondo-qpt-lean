module

public import Kondo.Model

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V]

variable {D : Type} [Fintype D]

def bonds (f : V → D → V) (w : V → D → ℝ) (i j : V) : ℝ :=
  ∑ a, if f i a = j then w i a else 0

/-- Zero flux. False and true are A and B. The cell period is L+3. -/
abbrev Honey (L : ℕ) := Bool × ZMod (L+3) × ZMod (L+3)
def honeyStep {L : ℕ} (x : Honey L) (a : Fin 3) : Honey L :=
  (!x.1, x.2.1 + (if a = 1 then (if x.1 then 1 else -1) else 0),
    x.2.2 + (if a = 2 then (if x.1 then 1 else -1) else 0))
def honeyJ (L : ℕ) := bonds (@honeyStep L) (fun _ _ => 1)
def honeyColor {L : ℕ} (x : Honey L) : ℝ := if x.1 then -1 else 1

/-- Period 4m+6. A direction consists of an axis and a sign (true for +). -/
abbrev Axis := Fin 3
abbrev Period (m : ℕ) := ZMod (4*m+6)
abbrev Cube (m : ℕ) := Axis → Period m
def delta {m : ℕ} (d : Axis × Bool) : Cube m :=
  Pi.single d.1 (if d.2 then 1 else -1)
def step {m : ℕ} (x : Cube m) (d : Axis × Bool) : Cube m := x + delta d
def stagger {m : ℕ} (t : Period m) : ℝ :=
  if t.val % 2 = 0 then 1 else -1
def gauge {m : ℕ} (x : Cube m) (a : Axis) : ℝ :=
  ∏ b : Axis, if b < a then stagger (x b) else 1
def cubeJ (m : ℕ) := bonds (@step m) (fun x d => gauge x d.1)
def cubeColor {m : ℕ} (x : Cube m) : ℝ := ∏ b : Axis, stagger (x b)

def ordering (V : Type) [Fintype V] : V → ℕ := fun x => (Fintype.equivFin V x).val

theorem ordering_injective (V : Type) [Fintype V] : Function.Injective (ordering V) :=
  Fin.val_injective.comp (Fintype.equivFin V).injective

variable (f : V → D → V) (w : V → D → ℝ)

omit [Fintype V] in
theorem bonds_at (i : V) (h : Function.Injective (f i)) (a : D) :
    bonds f w i (f i a) = w i a := by
  simp [bonds, h.eq_iff]

theorem bonds_sq (i : V) (h : Function.Injective (f i)) (hw : ∀ a, (w i a)^2 = 1) :
    ∑ j : V, (bonds f w i j)^2 = (Fintype.card D : ℝ) := by
  have hh (j : V) : (bonds f w i j)^2 =
      ∑ a, if f i a = j then (1 : ℝ) else 0 := by
    by_cases he : ∃ a, f i a = j
    · obtain ⟨a, rfl⟩ := he
      simp [bonds_at f w i h, h.eq_iff, hw]
    · push Not at he
      simp [bonds, he]
  simp_rw [hh]
  rw [sum_comm]
  simp

omit [Fintype V] in
theorem bonds_symm (r : D ≃ D) (h : ∀ i j a, f i a = j ↔ f j (r a) = i)
    (hw : ∀ i a, w (f i a) (r a) = w i a) (i j : V) :
    bonds f w i j = bonds f w j i := by
  unfold bonds
  rw [← Equiv.sum_comp r (fun a => if f j a = i then w j a else 0)]
  apply sum_congr rfl
  intro a _
  by_cases he : f i a = j
  · subst j; simp [(h i (f i a) a).mp rfl, hw]
  · simp [he, mt (h i j a).mpr he]

omit [Fintype V] in
theorem bonds_zero (i : V) (h : ∀ a, f i a ≠ i) : bonds f w i i = 0 := by
  simp [bonds, h]

variable {L : ℕ}

theorem honey_mirror (x : Honey L) (a : Fin 3) : honeyStep (honeyStep x a) a = x := by
  obtain ⟨b,u,v⟩ := x
  cases b <;> fin_cases a <;> simp [honeyStep]

theorem honey_inj (x : Honey L) : Function.Injective (honeyStep x) := by
  have : Fact (1 < L+3) := ⟨by omega⟩
  obtain ⟨b,u,v⟩ := x
  intro a d
  cases b <;> fin_cases a <;> fin_cases d <;> simp [honeyStep]

theorem honey_bipartite (x : Honey L) (a : Fin 3) :
    honeyColor (honeyStep x a) = -honeyColor x := by
  cases h : x.1 <;> simp [honeyColor, honeyStep, h]

theorem honey_zero (x : Honey L) : honeyJ L x x = 0 := by
  apply bonds_zero
  intro a he
  have hh := congrArg Prod.fst he
  cases h : x.1 <;> simp [honeyStep,h] at hh

theorem honey_symm (x y : Honey L) : honeyJ L x y = honeyJ L y x := by
  apply bonds_symm _ _ (Equiv.refl _)
  · intro i j a
    constructor <;> rintro rfl <;> exact honey_mirror _ _
  · intros; rfl

theorem honey_sq (x : Honey L) : (∑ j, (honeyJ L x j)^2) = 3 := by
  simpa [honeyJ] using bonds_sq honeyStep (fun _ _ => 1) x (honey_inj x) (by simp)

end Kondo
