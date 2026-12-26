module

public import Kondo.CeilFlash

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

theorem Fits.shrink (k : Fits c π r v) (ctrl : Control v s r e) (hu : Bounded v s r e m)
    (hm1 : 1 ≤ m) (h : Pinned v s c r e m) : Pinned v s c r e (m/2) := by
  have hm : 0 ≤ m := by linarith
  intro q R B f W α hd hf hα hq hw
  have hr := k.pos
  have hv := vol_pos (R ∪ B)
  by_cases he : R = ∅
  · subst R
    rw [hq.empty hα]
    change |v.readBase q W 0| ≤ _
    simp [price]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  have ht : ∀ j, 0 ≤ toll c B j := fun j => (k.toll_pos _ _).le
  have tr := k.flash_travels s B α
  have hh (x : X) (hx : π x = i) (g : Obs X) (hg : Good s (R ∪ B) g)
      (hc : Charged π R α g) (u : Dir) :
      flash c s B α (R ∪ B) (addAt x (some u) g) (axis u) (price c B R) := by
    have hx' : π x ∈ R := hx.symm ▸ hi
    have ha := hc.add hg x (disjoint_left.mp hd hx') (some u)
    rw [insert_eq_of_mem hx'] at ha
    exact ⟨hg.add_mem (mem_union_left _ hx') _,Or.inr ⟨R,hd,rfl,ha,le_rfl⟩⟩
  have hs := k.remove q (by positivity : 0 ≤ m*r^W.length)
    (k.price_nonneg B R) ht tr hf (mem_union_left B hi) (Charged π R α)
    (hq.difference s i) (fun x _ hg => hg.vacant x) hh (fun hg => hu true hg hw)
    (fun hg => h.flash_bound hu hr hm hα q hw hg) (ctrl _ hm1 hu q W hw)
    (h.reset_bound k.toStable hm q hw hd hf hα hq hi) (k.charged_site B hi)
  exact hs.trans_eq (by ring)

theorem Fits.pinned (k : Fits c π r v) (ctrl : Control v s r e) (hu : Bounded v s r e 1) :
    Pinned v s c r e 1 := by
  have hr := k.pos
  have hd := k.δp
  have hh (n : ℕ) : Pinned v s c r e (c.δ⁻¹*(1/2)^n+1) := by
    induction n with
    | zero =>
      intro q R B f W α hR hf ha hq hw
      have hp := k.price_nonneg B R
      have hv := vol_pos (R ∪ B)
      refine (k.first_pin hu q hR hf ha hq hw).trans ?_
      rw [pow_zero,mul_one]
      gcongr; linarith
    | succ n ih =>
      have hi := k.shrink ctrl (hu.raise hr (m := c.δ⁻¹*(1/2)^n+1)
        (le_add_of_nonneg_left (by positivity))) (le_add_of_nonneg_left (by positivity)) ih
      intro q R B f W α hR hf ha hq hw
      have hp := k.price_nonneg B R
      have hv := vol_pos (R ∪ B)
      refine (hi q hR hf ha hq hw).trans ?_
      rw [pow_succ]
      gcongr; linarith
  have ht : Tendsto (fun n : ℕ => c.δ⁻¹*(1/2)^n+1) atTop (𝓝 (1:ℝ)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul c.δ⁻¹ |>.add_const 1
  intro q R B f W α hR hf ha hq hw
  exact ge_of_tendsto (((ht.mul_const _).mul_const _).mul_const _)
    (Eventually.of_forall fun n => hh n q hR hf ha hq hw)

end Gas

end Kondo
