module

public import Kondo.CoilPacket
public import Kondo.RevCap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Coil

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d : ℝ} {u a : ℂ}

open MeasureTheory Set Levels
variable {lo hi : ℝ} {b v : ℕ → ℝ} {g : ℕ → ℝ → ℝ}

structure Gate (g : ℕ → ℝ → ℝ) (v : ℕ → ℝ) : Prop where
  nn : ∀ i s, 0 ≤ g i s
  cap : ∀ i s, g i s ≤ 1/9
  int : ∀ i, IntegrableOn (g i) (Ioi 0)
  val : ∀ i, (∫ s in Ioi 0, g i s) = 2*π*v i

def shifted (n : ℕ) (s : ℝ) := w (n+1) s/9

theorem even_gate : Gate raise feeA := by
  refine ⟨raise_nn,fun i t =>
    (sub_le_self _ (w_pos (i+1) t).le).trans (w_cap i t),raise_integrable,fun n => ?_⟩
  rw [raise_integral,feeA]
  ring

theorem odd_gate : Gate shifted feeB := by
  refine ⟨fun i s => div_nonneg (w_pos _ _).le (by norm_num),fun i s => ?_,
    fun i => (w_int _).div_const _,fun n => ?_⟩
  · unfold shifted
    linarith only [w_cap (i+1) s]
  unfold shifted
  rw [integral_div,w_integral,feeB]
  ring

theorem Gate.price (hg : Gate g v) (b : ℕ → ℝ) (m : ℕ) :
    (∫ s in Ioi 0, series b g m s) = 2*π*bill b v m := by
  unfold series bill
  rw [integral_finsetSum _ (fun i _ => (hg.int i).const_mul _),Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul,hg.val]; ring

theorem Gate.cap160 (hg : Gate g v) (h : Packet b m v lo hi) (s : ℝ) :
    series (stop b m) g 160 s ≤ 12 := by
  have hh := sum_le_sum (s := range 160) fun i _ =>
    mul_le_mul_of_nonneg_left (hg.cap i s) (nn_conv h.nn i)
  rw [← Finset.sum_mul] at hh
  have ht := pow_le_pow_left₀ (sum_nonneg fun i _ => h.nn i) h.mass 2
  unfold series
  linarith only [hh,ht,(Reverse.bounds _ h.nn 160).1]

def approx (b : ℕ → ℝ) (m : ℕ) (s : ℝ) := ∑ i ∈ range m, b i * w i s

theorem Gate.cost (hg : Gate g v) (h : Packet b m v lo hi) (ha : 0 ≤ d)
    (he : ∀ i j, d*(w i s*w j s) = g (i+j) s) :
    series (stop b m) g 160 s ≤ d*approx b m s^2 ∧
    d*approx b m s^2 ≤ series (stop b m) g (2*m) s := by
  have ht : approx b m s = ∑ i ∈ range m, stop b m i*w i s :=
    sum_congr rfl fun i hi => by rw [stop,ite_eq_left (mem_range.mp hi)]
  rw [ht]
  obtain ⟨hl,hu⟩ := Reverse.squeeze _ _ _ h.nn ha he
  refine ⟨le_trans ?_ hl,hu⟩
  exact sum_le_sum_of_subset_of_nonneg (range_mono h.count)
    (fun i _ _ => mul_nonneg (nn_conv h.nn i) (hg.nn i s))

end Coil

end Kondo
