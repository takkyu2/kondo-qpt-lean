module

public import Kondo.Rim

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

theorem honey_gaussian (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ f : Honey L → ℝ,
      let K := freeK (honeyJ L) d
      minEnergy (rkky K honeyColor) - ε * Fintype.card (Honey L) ≤
        minEnergy (bentSpin K honeyColor f) := by
  obtain ⟨C,hc,h⟩ := Mirror.Repairs.subextensive hd hε
  obtain ⟨N,hN⟩ := exists_nat_gt (48*C)
  refine ⟨N+3,?_⟩
  intro L hL f
  have hn : L+3 = 4*((L-3)/4)+6+(L-3)%4 := by omega
  apply h _ _ _ _ (Mirror.honey_repair hn (by omega)) _ f
  simp only [Honey,Fintype.card_prod,Fintype.card_bool,ZMod.card,Nat.cast_mul,Nat.cast_add,
    Nat.cast_ofNat]
  have hu : 48*C ≤ (L:ℝ)+3 := by
    have hl : (N:ℝ) ≤ L := by exact_mod_cast (by omega : N ≤ L)
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (L:ℝ)+3)]

end Kondo
