module

public import Kondo.RevLimit
public import Kondo.RevPoly
public import Kondo.RevDomain
public import Kondo.RevMajor
public import Kondo.RevExtra

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

open DOS
variable {N : ℕ} [NeZero N]

open MeasureTheory Set Levels
variable {f h : ℝ → ℝ} {s d C B : ℝ}

variable {L : ℕ}

structure Size (L : ℕ) (d : ℝ) : Prop where
  pos : 0 < d
  cap : d ≤ 1/80000000
  box : 10000000 ≤ L+3
  large : 1000000 ≤ ((L:ℝ)+3)*d

theorem eventually_size (hd : 0 < d) (ht : d ≤ 1/80000000) :
    ∀ᶠ L : ℕ in atTop, Size L d := by
  obtain ⟨M,hM⟩ := exists_nat_gt (1000000/d)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 10000000] with L hm hn
  exact ⟨hd,ht,by omega,(div_le_iff₀ hd).mp
    (by linarith [show (M:ℝ) ≤ L by exact_mod_cast hm])⟩

theorem Size.clip (h : Size L d) (x : Honey L) :
    ∀ s ∈ Ioc d (2*d), qSq (honeyJ L) x s ≤ 0.00000025/d :=
  fun _ hs => small L x h.pos h.cap (by linarith only [h.large]) hs

theorem Size.tiny (h : Size L d) : mom (L+3) (L+2)/d ≤ 0.0000017 := by
  have hh := h.box
  have hu := (index_bounds (by omega : 160 ≤ L+2) (by omega : L+2 < L+3) (by omega)).2
  rw [div_le_iff₀ h.pos]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (L:ℝ)+3)
  push_cast at hu
  linarith only [hu,h.large]

theorem Size.low (h : Size L d) (x : Honey L) (hm : m = 10000000) :
    0.22384 ≤ kernelNorm (honeyJ L) d x := by
  have hb : m ≤ L+3 := hm.symm ▸ h.box
  have hl := tails_lower h.pos (qSq_int honey_symm h.pos x)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (poly_integrable (L+3) m)
    (fun s _ => poly_cap hm hb s) (fun s hs => by
      rw [(DOS.honey_modes x).q honey_symm (h.pos.trans hs)]
      exact partial_le (h.pos.trans hs) _)
  rw [poly_integral,tails_qSq honey_symm h.pos] at hl
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [hl,h.cap,pi_gt_three,mul_le_mul_of_nonneg_left
    (acc_lower hm.ge hb) pi_pos.le]

theorem Size.high (h : Size L d) (x : Honey L) :
    kernelNorm (honeyJ L) d x ≤ 0.2243 := by
  have ht := tails_upper h.pos (qSq_int honey_symm h.pos x) (h.clip x)
  rw [tails_qSq honey_symm h.pos] at ht
  have hu := int_upper (B := mom (L+3) (L+2)) h.pos (qSq_int honey_symm h.pos x)
    (poly_integrable (L+3) (L+2)) (partial_nn _ _) (fun s hs => by
      rw [(DOS.honey_modes x).q honey_symm (h.pos.trans hs)]
      exact partial_ge (h.pos.trans hs) _)
  rw [poly_integral] at hu
  have hb := h.box
  have hh := acc_upper (by omega : 160 ≤ L+2) (by omega : L+2 ≤ L+3) (by omega)
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [ht,hu,h.tiny,pi_gt_three,mul_le_mul_of_nonneg_left hh pi_pos.le]

theorem Size.norm (h : Size L d) (x : Honey L) :
    0.22384 ≤ kernelNorm (honeyJ L) d x ∧ kernelNorm (honeyJ L) d x ≤ 0.2243 :=
  ⟨h.low x rfl,h.high x⟩

end Reverse

end Kondo
