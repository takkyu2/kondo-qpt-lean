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


theorem someA (hv : 165 < N) (hn : n+2 < N) :
    (0 ≤ cI N n ∧ cI N n ≤ 0.5*mom N n) ∧
    (0 ≤ cC N n ∧ cC N n ≤ 1*mom N n) := by
  have hh : cI N n ≤ 0.5*mom N n := by
    unfold cI
    linarith only [delta_nn N n]
  rcases lt_or_ge n 160 with h|h
  · refine ⟨⟨(startI hv).pos h,hh⟩,(startC hv).pos h,?_⟩
    unfold cC
    linarith only [hh,(startV hv).pos h]
  have ht := mul_le_mul_of_nonneg_right (show (160:ℝ) ≤ n by exact_mod_cast h) (delta_nn N n)
  have ha := (ratio h (by omega : n+1<N)).1
  have hd : mom N n=mom N (n+1)+Reverse.delta N n := by unfold Reverse.delta; ring
  obtain ⟨hb,hc⟩ := (capEV h hn).2.2
  refine ⟨⟨?_,hh⟩,?_,?_⟩ <;> simp only [cC,cI] <;>
    linarith only [ha,hb,hc,hd,ht,delta_nn N n]

theorem packetI (hm : 160 ≤ m) (hv : 2*m ≤ N) :
    Packet (cI N) m feeA 0.001544 0.001780 := by
  convert packA (R := 0.5) (hi := 0.001780) hm hv (startI (by omega)) cert_inner
    (by norm_num) (by norm_num) (fun i hi => (someA (by omega) (by omega : i+2<N)).1)
    (by norm_num) using 1
  norm_num

theorem packetC (hm : 160 ≤ m) (hv : 2*m ≤ N) :
    Packet (cC N) m feeA 0.000718 0.001657 := by
  convert packA (R := 1) (hi := 0.001657) hm hv (startC (by omega)) cert_outer
    (by norm_num) (by norm_num) (fun i hi => (someA (by omega) (by omega : i+2<N)).2)
    (by norm_num) using 1
  norm_num

end Coil

end Kondo
