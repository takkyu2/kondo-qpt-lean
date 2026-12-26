module

public import Kondo.TrailData
public import Kondo.TrailPair

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

theorem profile_cap (m : Mild o J g u a) (l : Label V) (d : Run V)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Cap (profile o J g u a l d s) (amount J a l.1 d) := by
  rcases d with _|⟨n,r⟩
  · obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u m.sym)
    have hc := Slab.bare m.inj m.sym m.diag (by norm_num : (0:ℝ) ≤ 3) m.row m.g0 m.u0
      (show 2*3+(3*g/4+u/2) ≤ 8 by linarith [m.onsite])
    exact tail_cap L hc m.inj m.pos m.small _ (Nat.succ_pos _) hs
  · rw [profile,amount]
    have hh := score_cap m.inj m.diag m.g0 m.u0 m.onsite l r
    refine (hh.scale _).mono (mul_le_mul_of_nonneg_right ?_ hh.1)
    have hp := m.pos
    rw [abs_div,abs_pow,abs_neg,abs_of_nonneg (mul_nonneg hs.1 (by positivity)),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ n.val.factorial)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hs.1 (by positivity))
      (mul_le_of_le_one_left (by positivity) hs.2) _) (by positivity)

def system (m : Mild o J g u a) : Polymer.Cloud (Label V) (Run V) V where
  home := Prod.fst
  area l := extent l.1
  path := profile o J g u a
  bound l := amount J a l.1
  base l := root_extent l.1
  cont := profile_cont _ _ _ _ _
  cap := profile_cap m
  apart := by
    intro l k d e h x y
    rcases d with _|⟨n,r⟩
    · exact False.elim (disjoint_left.mp h (mem_univ _) (root_extent _ _))
    rcases e with _|⟨n',p⟩
    · exact False.elim (disjoint_left.mp h (root_extent _ _) (mem_univ _))
    exact scaled_sep (body_sep m.inj J g u l k r p h) _ _

theorem profile_same (o : V → ℕ) (g u a : ℝ) (l : Label V) (d : Run V)
    (hc : ∀ i ∈ extent l.1 d, ∀ j ∈ extent l.1 d, J i j = K i j) :
    profile o J g u a l d = profile o K g u a l d := by
  rcases d with _|⟨n,r⟩
  · have he : J = K := by funext i j; exact hc _ (mem_univ _) _ (mem_univ _)
    rw [he]
  · simp only [profile,body_same o g u l r hc]

end Growth

end Kondo
