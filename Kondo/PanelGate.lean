module

public import Kondo.PanelFace

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Mirror

variable {m n : ℕ} {t b : Period m} {x y : Panel m n} {u : ℝ}

theorem cut_color (hx : front b x) (hy : ¬front b (visit x 0)) :
    tint x * bar b (topRow x) = 1 := by
  let _ : Fact (1 < 4*m+6) := ⟨by omega⟩
  have h1 : (1 : Period m).val = 1 := ZMod.val_one _
  rcases x with ⟨s,r,q⟩
  cases s
  · have ha : r + 1 ≠ b := by
      intro h
      have he : r - b = -1 := by rw [← h]; abel
      change inside (r-b) at hx
      rw [inside,he,ZMod.val_neg_one] at hx
      omega
    simp [tint,topRow,bar,ha]
  have ht : r = b := by
    by_contra hh
    have hn := mt (ZMod.val_eq_zero (r-b)).mp (sub_ne_zero.mpr hh)
    change inside (r-b) at hx
    apply hy
    simp only [front,visit,vertical,↓reduceIte]
    rw [show r + -1 - b = r - b - 1 by abel]
    unfold inside at *
    rw [ZMod.val_sub (by omega),h1]
    omega
  simp [tint,topRow,bar,ht]

theorem gate (hx : front b x) (hy : ¬front b y) (hj : netJ b u x y ≠ 0) :
    y = reverseRow b x ∧ tint x * netJ b u x y = u := by
  obtain ⟨a,rfl⟩ := bonds_cover visit (link b u) x y hj
  have ha : a = 0 := by
    by_contra hn
    exact hy (by simp only [front,visit,ite_eq_right hn]; exact hx)
  subst a
  constructor
  · have he : vertical x - b = (x.2.1-b) + (if !x.1 then 1 else -1) := by
      cases hx : x.1 <;> simp [vertical,hx] <;> abel
    have hn : ¬inside (vertical x-b) := hy
    rw [he] at hn
    have hg := (fall hx (!x.1) hn).1
    rw [← he] at hg
    have hv : vertical x = opposite b x.2.1 := by rw [opposite,← hg,sub_add_cancel]
    simp [reverseRow,visit,hv]
  rw [netJ,bonds_at visit _ x (visit_inj x),link,ite_eq_left rfl,mul_left_comm,cut_color hx hy,mul_one]

end Mirror

end Kondo
