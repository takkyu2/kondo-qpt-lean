module

public import Kondo.CoilPacket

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

theorem packB (hm : 160 ≤ m) (hv : m+2<N)
    (hs : Start b f) (hc : cover f x y r t) (hr : 0 ≤ R) (ht : r ≤ 10000)
    (hb : ∀ i, 160 ≤ i → i < m → 0 ≤ b i ∧ b i ≤ R*Reverse.delta N i)
    (hu : y/1000000+((r/1000+R*0.011)^2-t/1000)*0.04457/108 ≤ hi) :
    Packet b m feeB (x/1000000) hi := by
  have h0 (i : ℕ) : 0 ≤ stop b m i := by
    unfold stop
    split
    · rcases lt_or_ge i 160 with h|h
      · exact hs.pos h
      exact (hb i h ‹_›).1
    exact le_rfl
  have h1 (i : ℕ) (hx : 160 ≤ i) : stop b m i ≤ R*Reverse.delta N i := by
    unfold stop
    split
    · exact (hb i hx ‹_›).2
    exact mul_nonneg hr (delta_nn _ _)
  obtain ⟨hl,hh,hsum,h2⟩ := initialB (hs.stop_eq hm) hc
  refine ⟨hm,h0,?_,hl,?_⟩
  · linarith only [hsum,show (r:ℝ) ≤ 10000 by exact_mod_cast ht]
  have hd := sum_delta h1 (by omega : 160 ≤ 2*m) (by omega) hr
  have hx := pow_le_pow_left₀ (sum_nonneg (s := range (2*m)) (fun i _ => h0 i))
    (hd.trans (add_le_add_left hsum _)) 2
  linarith only [hh,hu,h2,hx,tailB h0 (by omega : 160 ≤ 2*m)]

end Coil

end Kondo
