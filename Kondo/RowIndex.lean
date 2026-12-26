module

public import Kondo.HoneyChart

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Mirror

variable {m n h : ℕ} {r : Period m} {x y : Panel m n}

theorem chart_bijective (hn : n+3 = 4*m+6+h) :
    Function.Bijective (putDown : Frame m h n → Honey n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (x|x) (y|y) he
    · exact congrArg Sum.inl (place_inj hn he)
    · exact False.elim (place_ne_lay hn x y he)
    · exact False.elim (place_ne_lay hn y x he.symm)
    exact congrArg Sum.inr (lay_inj hn he)
  simp only [Frame,Panel,Honey,Period,Fringe,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,ZMod.card]
  rw [hn]
  ring

def chart (hn : n+3 = 4*m+6+h) (a : Axis) : Frame m h n ≃ Honey n :=
  (Equiv.ofBijective putDown (chart_bijective hn)).trans (steerHoney a)

theorem chart_color (hn : n+3 = 4*m+6+h) (a : Axis) (x : Frame m h n) :
    honeyColor (chart hn a x) = idleColor tint x := by cases x <;> rfl

theorem rotateJ (a : Axis) (x y : Honey n) :
    honeyJ n (steerHoney a x) (steerHoney a y) = honeyJ n x y := by
  unfold honeyJ bonds
  rw [← Equiv.sum_comp (Equiv.swap (0 : Axis) a)]
  apply sum_congr rfl
  intro d _
  rw [steer_step]
  by_cases he : honeyStep x d = y <;> simp [(steerHoney a).injective.eq_iff,he]

def stripK (hn : n+3 = 4*m+6+h) (a : Axis) (u : ℝ) :=
  extendK (chart hn a) (netJ 0 u)

theorem strip_symm (hn : n+3 = 4*m+6+h) (a : Axis) (u : ℝ) (x y : Honey n) :
    stripK hn a u x y = stripK hn a u y x := extend_sym _ (net_sym _ _) _ _

theorem strip_bip (hn : n+3 = 4*m+6+h) (a : Axis) (u : ℝ) :
    bipartite (stripK hn a u) honeyColor :=
  extend_bip _ (net_bip _ _) (chart_color hn a)

theorem strip_tracks (hn : n+3 = 4*m+6+h) (a : Axis) (x : Panel m n) :
    Tracks (stripK hn a 1) (stripK hn a 0) honeyColor (chart hn a (.inl x))
      (chart hn a (.inl (visit x 0))) :=
  (tracks_visit x).extend _ (chart_color hn a)

end Mirror

end Kondo
