module

public import Kondo.SideMin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Set

namespace Path

variable {a b x v : ℝ} {f : ℝ → ℝ}

/-- A smooth upper test at each parameter suffices. The minimizing state may
change discontinuously at level crossings. -/
def Contact (E P : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ∃ v w, f t = E t ∧ (∀ s, E s ≤ f s) ∧
    HasDerivAt f v t ∧ HasDerivAt P w t ∧ |v| ≤ w

def Attain (E : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ p : ℝ → ℝ, Continuous p → ∃ t ∈ Icc a b, IsMinOn (fun s => E s - p s) (Icc a b) t

variable {E P : ℝ → ℝ}

theorem rising (hab : a < b) (h : Attain E a b) (hc : Continuous P)
    (ht : ∀ t ∈ Icc a b, Contact E P t) : E b - E a ≤ P b - P a := by
  by_contra! he
  let m := (E b - E a - (P b - P a))/(2*(b-a))
  have hm : 0 < m := div_pos (by linarith) (by linarith)
  have hs : m * (2*(b-a)) = E b - E a - (P b - P a) :=
    div_mul_cancel₀ _ (by linarith)
  let p := fun s => P s + s*m
  obtain ⟨t,hx,hl⟩ := h p (hc.add (continuous_id.mul continuous_const))
  have htb : t < b := by
    apply lt_of_le_of_ne hx.2
    intro htb
    have hl' : E t - p t ≤ E a - p a := hl (left_mem_Icc.mpr hab.le)
    rw [htb] at hl'
    unfold p at hl'
    nlinarith
  obtain ⟨f,v,w,hf,hup,hv,hw,hb⟩ := ht t hx
  have hmin : IsMinOn (fun s => f s - p s) (Icc a b) t := by
    intro s hy
    change f t - p t ≤ f s - p s
    rw [hf]
    exact (hl hy).trans (sub_le_sub (hup s) le_rfl)
  have hd := min_right hx.1 htb hmin (hv.sub (hw.add ((hasDerivAt_id' t).mul_const m)))
  linarith [(le_abs_self _).trans hb]

theorem falling (hab : a < b) (h : Attain E a b) (hc : Continuous P)
    (ht : ∀ t ∈ Icc a b, Contact E P t) : E a - E b ≤ P b - P a := by
  by_contra! he
  let m := (E a - E b - (P b - P a))/(2*(b-a))
  have hm : 0 < m := div_pos (by linarith) (by linarith)
  have hs : m * (2*(b-a)) = E a - E b - (P b - P a) :=
    div_mul_cancel₀ _ (by linarith)
  let p := fun s => -(P s + s*m)
  obtain ⟨t,hx,hl⟩ := h p (hc.add (continuous_id.mul continuous_const)).neg
  have hat : a < t := by
    apply lt_of_le_of_ne hx.1
    intro hat
    have hl' : E t - p t ≤ E b - p b := hl (right_mem_Icc.mpr hab.le)
    rw [← hat] at hl'
    unfold p at hl'
    nlinarith
  obtain ⟨f,v,w,hf,hup,hv,hw,hb⟩ := ht t hx
  have hmin : IsMinOn (fun s => f s - p s) (Icc a b) t := by
    intro s hy
    change f t - p t ≤ f s - p s
    rw [hf]
    exact (hl hy).trans (sub_le_sub (hup s) le_rfl)
  have hd := min_left hat hx.2 hmin (hv.sub (hw.add ((hasDerivAt_id' t).mul_const m)).neg)
  linarith [(neg_le_abs _).trans hb]

theorem variation (hab : a < b) (h : Attain E a b) (hc : Continuous P)
    (ht : ∀ t ∈ Icc a b, Contact E P t) : |E b - E a| ≤ P b - P a := by
  rw [abs_le]
  exact ⟨by linarith [falling hab h hc ht],rising hab h hc ht⟩

end Path

end Kondo
