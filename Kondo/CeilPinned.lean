module

public import Kondo.CeilBound

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

open Kondo.Wick

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L : X → X → ℝ} {r d e a m T : ℝ} {s : Spins π} {S R B : Finset V}
  {f : Obs X} {p : Tag} {W : List (Field X)} {i : V} {t : V → ℝ}
  {v : View J F L}

variable {c : Rates X V}

def flash (c : Rates X V) (s : Spins π) (B : Finset V) (α : Tag)
    (S : Finset V) (f : Obs X) (p : Tag) (T : ℝ) :=
  Good s S f ∧ (1 ≤ T ∨ ∃ R, Disjoint R B ∧ S = R ∪ B ∧
    Charged π R (α+p) f ∧ price c B R ≤ T)

theorem Stable.flash_travels (h : Stable c π r) (s : Spins π) (B : Finset V) (α : Tag) :
    Travels π s (toll c B) (flash c s B α) where
  good h := h.1
  add := by
    rintro S f p T ⟨hg,hd⟩ z u
    refine ⟨hg.add z _,?_⟩
    rcases hd with hm|⟨R,hd,rfl,hq,hR⟩
    · exact Or.inl (hm.trans (le_add_of_nonneg_right (h.toll_pos _ _).le))
    by_cases hz : π z ∈ B
    · exact Or.inl ((h.hit hz).trans (le_add_of_nonneg_left ((h.price_nonneg _ _).trans hR)))
    refine Or.inr ⟨insert (π z) R,disjoint_insert_left.mpr ⟨hz,hd⟩,?_,?_,
      (h.price_insert _ _ _).trans (by gcongr)⟩
    · simp
    rw [← add_assoc]
    exact hq.add hg z hz (some u)

def Pinned (v : View J F L) (s : Spins π) (c : Rates X V) (r e m : ℝ) :=
  ∀ q {R B f W α}, Disjoint R B → Good s (R ∪ B) f → α ≠ 0 → Charged π R α f →
    (-1:ℝ)^W.length = e → |v.base q f W| ≤ m*r^W.length * vol (R ∪ B) * price c B R

theorem Charged.empty (h : Charged π ∅ p f) (hp : p ≠ 0) : f = 0 := by
  funext b
  by_contra hn
  exact hp (by simpa [totalTag] using (h b hn).symm)

theorem Stable.first_pin (h : Stable c π r) (hu : Bounded v s r e 1) :
    Pinned v s c r e c.δ⁻¹ := by
  intro q R B f W α _ hf hα hq hw
  have hr := h.pos
  have hd := h.δp
  have hv := vol_pos (R ∪ B)
  by_cases he : R = ∅
  · subst R
    rw [hq.empty hα]
    change |v.readBase q W 0| ≤ _
    simp [price]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  refine (hu q hf hw).trans ?_
  have h1 := (h.toll_le B i).trans (h.price_mem B hi)
  calc
    _ = c.δ⁻¹*r^W.length * vol (R ∪ B) * c.δ := by field_simp
    _ ≤ _ := by gcongr

end Gas

end Kondo
