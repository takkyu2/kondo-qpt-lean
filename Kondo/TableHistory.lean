module

public import Kondo.TableLocal
public import Kondo.GasBalance

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {X V : Type} {π : X → V} {U Z : V → Mono} {z : List X} {x : X}
  {b c : Config X Mark} {i : V}

theorem collect_degree (π : X → V) (b : Config X Mark) (i : V) (U : V → Mono)
    (hz : z.Nodup) :
    (collect π z b U i).tag =
      (∑ x ∈ z.toFinset, if π x = i then letter (b x) else 0) + (U i).tag := by
  induction z generalizing U with
  | nil => simp [collect]
  | cons x z ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hz
    rw [show collect π (x::z) b U = collect π z b (attachSlot π b U x) from rfl,
      ih _ hd,attach_tag,List.toFinset_cons,sum_insert (by simpa using hn)]
    abel

variable [Fintype X]

def spins (π : X → V) (hz : Surface z) : Spins π where
  τ i b := (collect π z b (emptyPacket V) i).tr
  norm i b := (Mono.tr_le _).trans_eq (by rw [collect_at];simp [emptyPacket,Mono.one])
  empty i b h := by
    rw [collect_empty (U := emptyPacket V) (i := i) rfl (fun x _ => h x),Mono.tr_one]
  local_at i b c h := congrArg Mono.tr (collect_local (i := i) (U := emptyPacket V) (Z := emptyPacket V) rfl (fun x _ => h x))
  closed i b h := by
    have hh := Mono.tr_tag _ h
    rw [collect_degree _ _ _ _ hz.1,show z.toFinset = univ by ext x; simp [hz.2]] at hh
    simpa [grade,emptyPacket,Mono.one] using hh

variable [Fintype V]

theorem history_good (hz : Surface z) {S : Finset V} (h : ∀ j, |(U j).coeff| ≤ 1)
    (hem : ∀ j, j ∉ S → U j = Mono.one) : Good (spins π hz) S (history π z U) where
  norm b := by
    rw [history,packetTrace,abs_prod]
    apply le_trans (b := ∏ _i : V, (1:ℝ))
    · exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
        (Mono.tr_le _).trans (by rw [collect_at];exact h i)
    simp
  local_at i hi b := by
    rw [history,history,packetTrace,packetTrace,← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase (f := fun j => (collect π z (clear π i b) U j).tr) _ (mem_univ i)]
    rw [collect_empty (hem i hi) (fun x _ => clear_clean _ _ _),Mono.tr_one,one_mul]
    congr 1
    · exact congrArg Mono.tr (collect_local (hem i hi) (fun _ _ _ => rfl))
    exact prod_congr rfl fun j hj => congrArg Mono.tr (collect_local rfl fun x _ hx =>
      by simp [clear,hx,(mem_erase.mp hj).1])

end Gas

end Kondo
