module

public import Kondo.CoilPackB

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


theorem packetE (hm : 160 ≤ m) (hv : 2*m ≤ N) :
    Packet (cE N) m feeB 0.000411 0.000420 := by
  have hx (n : ℕ) (hn : 160 ≤ n) (ht : n < m) : 0 ≤ cE N n ∧ cE N n ≤ 1.5*Reverse.delta N n := by
    have hh := capEV hn (by omega : n+2<N)
    exact ⟨(delta_nn N n).trans hh.1,hh.2.1⟩
  convert packB (hi := 0.000420) hm (by omega : m+2<N) (startE (by omega)) cert_skew
    (by norm_num) (by decide) hx (by norm_num) using 1
  norm_num

theorem packetV (hm : 160 ≤ m) (hv : 2*m ≤ N) :
    Packet (cV N) m feeB 0.007112 0.007274 := by
  have hx (n : ℕ) (hn : 160 ≤ n) (ht : n < m) : 0 ≤ cV N n ∧ cV N n ≤ 6.5*Reverse.delta N n := by
    obtain ⟨ha,hb⟩ := (capEV hn (by omega : n+2<N)).2.2
    exact ⟨by linarith only [ha,delta_nn N n],hb⟩
  convert packB (hi := 0.007274) hm (by omega : m+2<N) (startV (by omega)) cert_axis
    (by norm_num) (by decide) hx (by norm_num) using 1
  norm_num

theorem packetW (hm : 160 ≤ m) (hv : 2*m ≤ N) :
    Packet (cW N) m feeB 0.000627 0.000766 := by
  have hx (n : ℕ) (hn : 160 ≤ n) (ht : n < m) : 0 ≤ cW N n ∧ cW N n ≤ 13*Reverse.delta N n := by
    have hh := capWZ hn (by omega : n+3<N)
    exact ⟨hh.1,hh.2.1⟩
  convert packB (hi := 0.000766) hm (by omega : m+2<N) (startW (by omega)) cert_far
    (by norm_num) (by decide) hx (by norm_num) using 1
  norm_num

theorem packetZ (hm : 160 ≤ m) (hv : 2*m ≤ N) :
    Packet (cZ N) m feeB 0.001216 0.001318 := by
  have hx (n : ℕ) (hn : 160 ≤ n) (ht : n < m) : 0 ≤ cZ N n ∧ cZ N n ≤ 8*Reverse.delta N n := by
    exact (capWZ hn (by omega : n+3<N)).2.2
  convert packB (hi := 0.001318) hm (by omega : m+2<N) (startZ (by omega)) cert_last
    (by norm_num) (by decide) hx (by norm_num) using 1
  norm_num

end Coil

end Kondo
