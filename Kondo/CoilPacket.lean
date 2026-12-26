module

public import Kondo.CoilSumB
public import Kondo.CoilStart
public import Kondo.CoilCert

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

variable {b : ℕ → ℝ} {f : ℕ → ℕ} {x y r t : ℕ} {R : ℝ}
variable {lo hi : ℝ} {v : ℕ → ℝ}

structure Packet (b : ℕ → ℝ) (m : ℕ) (v : ℕ → ℝ) (lo hi : ℝ) : Prop where
  count : 160 ≤ m
  nn : ∀ i, 0 ≤ stop b m i
  mass : (∑ i ∈ range 160, stop b m i) ≤ 10
  low : lo ≤ bill (stop b m) v 160
  high : bill (stop b m) v (2*m) ≤ hi

theorem packA (hm : 160 ≤ m) (hv : 2*m ≤ N)
    (hs : Start b f) (hc : square f x y) (hr : 0 ≤ R) (ht : R ≤ 1)
    (hb : ∀ i < m, 0 ≤ b i ∧ b i ≤ R*mom N i)
    (hu : y/1000000+R^2*0.0225/24 ≤ hi) :
    Packet b m feeA (x/1000000) hi := by
  have h0 (i : ℕ) : 0 ≤ stop b m i ∧ stop b m i ≤ R*mom N i := by
    unfold stop
    split
    · exact hb i ‹_›
    exact ⟨le_rfl,mul_nonneg hr (mom_nn _ _)⟩
  obtain ⟨hl,hh⟩ := initialA (hs.stop_eq hm) hc
  refine ⟨hm,fun i => (h0 i).1,?_,hl,?_⟩
  · have h1 := sum_le_sum (s := range 160) fun i _ => (h0 i).2.trans
      (mul_le_of_le_one_left (mom_nn _ _) ht)
    have h2 := cap_sum le_rfl (by omega : 160 ≤ N) (by omega)
    push_cast at h2
    linarith only [h1,h2]
  have h1 := tailA (fun i => (h0 i).1) hr (fun i => (h0 i).2) (by omega : 160 ≤ 2*m)
    hv (by omega)
  linarith only [hh,hu,h1]

end Coil

end Kondo
