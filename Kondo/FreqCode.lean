module

public import Kondo.Chord

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

variable {N : ℕ} [NeZero N]

theorem arc_inj {i j : ZMod N} (ha : arc i = arc j) (hb : halfMark i = halfMark j) :
    i = j := by
  have he : nearZero i = nearZero j := (ZMod.val_injective N) ha
  rw [nearZero,nearZero,hb] at he
  split at he <;> simpa using he

def freqCode {c : ℕ} (hc : 0 < c) (i : ZMod N) : Fin N × Bool × Fin c :=
  (⟨arc ((c:ZMod N)*i), (nearZero ((c:ZMod N)*i)).val_lt⟩,halfMark ((c:ZMod N)*i),
    ⟨c*i.val/N, (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr (Nat.mul_lt_mul_of_pos_left i.val_lt hc)⟩)

theorem freqCode_inj {c : ℕ} (hc : 0 < c) :
    Function.Injective (freqCode (N := N) hc) := by
  intro i j h
  have hf : (c:ZMod N)*i = (c:ZMod N)*j :=
    arc_inj (congrArg (fun k => k.1.val) h) (congrArg (fun k => k.2.1) h)
  have hq : c*i.val/N = c*j.val/N := congrArg (fun k => k.2.2.val) h
  have hm := congrArg ZMod.val hf
  simp only [ZMod.val_mul,ZMod.val_natCast,Nat.mod_mul_mod] at hm
  apply ZMod.val_injective N
  apply Nat.mul_left_cancel hc
  calc
    _ = c*i.val % N + N * (c*i.val/N) := (Nat.mod_add_div _ _).symm
    _ = _ := by rw [hm,hq,Nat.mod_add_div]

theorem inj_sum {I K : Type} [Fintype I] [Fintype K]
    {f : I → K} (hf : Function.Injective f) (v : K → ℝ) (hv : ∀ k, 0 ≤ v k) :
    (∑ i, v (f i)) ≤ ∑ k, v k := by
  rw [← Finset.sum_image hf.injOn]
  exact sum_le_univ_sum_of_nonneg hv

theorem arcs_sum {c : ℕ} (hc : 0 < c) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ i : ZMod N, f (arc ((c:ZMod N)*i))) ≤ (∑ k ∈ range N, f k) * (2*c) := by
  have he := inj_sum (freqCode_inj (N := N) hc) (fun k => f k.1.val) (fun k => hf _)
  refine he.trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range,Fintype.sum_prod_type,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  simp
  ring

end DOS

end Kondo
