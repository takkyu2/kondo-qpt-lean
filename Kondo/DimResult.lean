module

public import Kondo.BandCap

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

open Dimer Conduct

theorem honey_dimer (L : ℕ) (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22)
    (hv : 80000 ≤ ((L:ℝ)+3)*g) :
    let K := freeK (honeyJ L) (g/20)
    let N := (Fintype.card (Honey L) : ℝ)
    (∀ i e, 0.0111 ≤ K (honeyStep i e) i) ∧ 0.0333*N ≤ offMass K ∧ offMass K ≤ 0.266*N ∧
    ∀ ω, Ground (H (ordering _) (honeyJ L) g 0) ω →
      offMass K/12 + 0.000037*N ≤ offMoment K honeyColor ω := by
  have hd : 0 < g/20 := by positivity
  have hu : g/20 ≤ 1/10000 := by linarith
  have he := honey_weight L hd hu
  have hl := mass_floor (honey_shell L) (cutoff_kernel honey_symm (honey_bip L) hd).2.1 he
  have hb := without_self (honeyJ L) (honey_self L hd hu)
    (fun x => (honey_frequencies L _ hd (by linarith) (by linarith) x).2.1)
  have hm := match_sum (K := freeK (honeyJ L) (g/20)) (σ := fun x => honeyStep x 0)
    (fun x => he x 0)
  dsimp only
  refine ⟨he,?_,by linarith only [hb],?_⟩
  · rw [Fintype.card_fin,Nat.cast_ofNat] at hl
    linarith only [hl]
  intro ω hw
  have hr := ground_rotation (ordering_injective _) honey_symm (honey_bip L)
    honey_connected hg le_rfl hw
  have hp := Dimer.identity (σ := fun x => honeyStep x 0) (honey_bip L).1
    (fun x => honey_bipartite x 0) (fun x => honey_mirror x 0) (s := 0.043)
    (by norm_num) (by norm_num) (freeK (honeyJ L) (g/20)) hw.1.1 hr
  have hc := ((honey_rkky L g hg ht hv).2.1 ω hw).1
  have hz := (DOS.small hg ht).error_le
  have hn : 0 ≤ (Fintype.card (Honey L) : ℝ) := by positivity
  linarith only [hp,hc,hb,hm,mul_le_mul_of_nonneg_left hz hn,hn]

theorem cube_dimer (m : ℕ) (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22) :
    let K := freeK (cubeJ m) (g/20)
    let N := (Fintype.card (Cube m) : ℝ)
    (∀ i e, 0.0067 ≤ K (step i e) i) ∧ 0.0402*N ≤ offMass K ∧ offMass K ≤ 0.321*N ∧
    ∀ ω, Ground (H (ordering _) (cubeJ m) g 0) ω →
      offMass K/12 + 0.000009*N ≤ offMoment K cubeColor ω := by
  have hd : 0 < g/20 := by positivity
  have hu : g/20 ≤ 1/10000 := by linarith
  have he := cube_weight m hd hu
  have hl := mass_floor (cube_shell m) (cutoff_kernel cube_symm (cube_bip m) hd).2.1 he
  have hb := without_self (cubeJ m) (cube_self m hd hu)
    (fun x => (cube_integrals m _ hd (by linarith) x).1)
  have hm := match_sum (K := freeK (cubeJ m) (g/20)) (σ := cubeMate)
    (fun x => he x (0,decide (cubeColor x = 1)))
  dsimp only
  refine ⟨he,?_,by linarith only [hb],?_⟩
  · rw [show (Fintype.card Six : ℝ) = 6 by norm_num] at hl
    linarith only [hl]
  intro ω hw
  have hr := ground_rotation (ordering_injective _) cube_symm (cube_bip m)
    cube_connected hg le_rfl hw
  have hp := Dimer.identity (cube_bip m).1 mate_color (mate_twice m) (s := 0.021)
    (by norm_num) (by norm_num) (freeK (cubeJ m) (g/20)) hw.1.1 hr
  have hc := ((cube_rkky m g hg ht).2.1 ω hw).1
  have hz := (DOS.small hg ht).error_le
  have hn : 0 ≤ (Fintype.card (Cube m) : ℝ) := by positivity
  linarith only [hp,hc,hb,hm,mul_le_mul_of_nonneg_left hz hn,hn]

end Kondo
