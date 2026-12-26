module

public import Kondo.GasScale
public import Kondo.GasRegular
public import Kondo.GasForm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {T : Type} [DecidableEq T] {N : T → Finset T} {w q : T → ℝ}
  {R S U : Finset T} {i : T} {b : ℝ}
variable {V : Type} [Fintype V] {X G : Finset T → Op V}

def line (X : Finset T → Op V) (U : Finset T) (t : ℝ) :=
  pack (scale X t) U

def slope (X : Finset T → Op V) (U : Finset T) (t : ℝ) :=
  ∑ S ∈ U.powerset, ((S.card:ℝ) * t^(S.card - 1)) • X S

def first (X : Finset T → Op V) (U : Finset T) :=
  ∑ i ∈ U, X {i}

omit [DecidableEq T] in
theorem line_deriv (X : Finset T → Op V) (U : Finset T) (t : ℝ) :
    HasDerivAt (line X U) (slope X U t) t :=
  HasDerivAt.fun_sum (u := U.powerset) (fun S _ => (hasDerivAt_pow S.card t).smul_const (X S))

omit [Fintype V] [DecidableEq T] in
theorem line_one (X : Finset T → Op V) (U : Finset T) : line X U 1 = pack X U := by
  simp [line,pack,scale]

theorem line_zero (p : Pieces N w X) (U : Finset T) : line X U 0 = 1 := by
  unfold line pack
  rw [sum_eq_single ∅]
  · simp [scale,p.nil]
  · intro S _ hs
    simp [scale,hs]
  · simp

omit [Fintype V] in
theorem slope_total (X : Finset T → Op V) (U : Finset T) (t : ℝ) :
    t • slope X U t = ∑ i ∈ U, pack (pin (scale X t) i) U := by
  rw [pin_total,slope,Finset.smul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [scale,smul_smul,smul_smul]
  cases S.card with
  | zero => simp
  | succ n => simp only [Nat.succ_sub_one,pow_succ]; ring_nf

theorem line_pos (p : Pieces N w X) (d : Dilute N w q) (U : Finset T)
    (hs : ∀ s, (line X U s)ᵀ = line X U s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < minEnergy (line X U t) := by
  refine min_path ht.1 (continuous_iff_continuousAt.mpr fun s =>
    (line_deriv X U s).continuousAt) ?_ (fun s _ => hs s) ?_
  · rw [line_zero p]; exact min_id
  · intro s h
    exact pack_regular (p.scale h.1) (d.scale ⟨h.1,h.2.trans ht.2⟩) U

end Polymer

end Kondo
