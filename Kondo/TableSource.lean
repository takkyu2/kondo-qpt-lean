module

public import Kondo.TableSum
public import Kondo.TableExchange

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {V X : Type} [Fintype V] {π : X → V} {z : List X}

def probe (i : V) := attach id i none (emptyPacket V)

theorem probe_packet (i : V) : packet (probe i) = (2:ℝ) • atSite i locZ := by
  rw [probe,packet_attach,packet_empty,mul_one]
  change atSite i (pauli (axis 2)) = _
  rw [switch_z,lift_smul]

theorem probe_good [Fintype X] (π : X → V) (hz : Surface z) (i : V) :
    Good (spins π hz) {i} (history π z (probe i)) := by
  apply history_good
  · intro j
    by_cases e : j = i
    · subst j
      simp [probe,attach,emptyPacket,Mono.left,Mono.one]
    simp [probe,attach,emptyPacket,Mono.one,e]
  intro j hj
  exact Function.update_of_ne (show j ≠ id i from mt mem_singleton.mpr hj) _ _

theorem standard_good [Fintype X] (π : X → V) (hz : Surface z) :
    Good (spins π hz) ∅ (history π z (emptyPacket V)) := by
  apply history_good
  · simp [emptyPacket,Mono.one]
  exact fun _ _ => rfl

theorem standard_one (π : X → V) (z : List X) :
    history π z (emptyPacket V) (blank X Mark) = 1 := by
  simp [history,collect_blank,packetTrace,emptyPacket,Mono.tr_one]

end Gas

end Kondo
