module

public import Kondo.PairForm
public import Kondo.PairCompact

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pairing

open Plane

variable {L : ℕ} {g u a k ε : ℝ} {d : Axis}
  {I D V : Type} [Fintype I] [Fintype D] [Fintype V] {p : I → V} {q : D → V}

variable {W : Site → Site → ℝ} {Y : ℕ → Site → Site → ℝ}

theorem closed_tests (hf : ∀ n, SpinForm (Y n))
    (hl : ∀ i j, Tendsto (fun n => Y n i j) atTop (𝓝 (W i j)))
    (hc : ∀ n, CanTest (table (Y n)) ε k) : CanTest (table W) ε k := by
  choose Z hz hd using hc
  have hm : ∀ᶠ n in atTop, ∀ s t x, |Z n s t x| ≤ ε+1/4 := by
    refine Eventually.of_forall fun n s t x => ?_
    have hb := hd n s t x
    have hx := (hf n).2.2.1 (s,x) (t,0)
    simp only [Nat.cast_ofNat] at hx
    cases s <;> cases t <;> simp only [table,honeySign,Bool.false_eq_true,↓reduceIte,neg_mul,
      mul_neg,one_mul,neg_neg] at hb <;> rw [abs_le] <;> constructor <;>
      linarith only [abs_le.mp hb,abs_le.mp hx]
  obtain ⟨B,ψ,hψ,ht⟩ := extract Z _ hm
  refine ⟨B,closed_edges (fun n => hz (ψ n)) ht,fun s t x => ?_⟩
  have h := ((hl (s,x) (t,0)).const_mul (honeySign (s,x)*honeySign (t,0))).comp hψ.tendsto_atTop
  exact le_of_tendsto (h.sub (ht s t x)).abs (Eventually.of_forall fun n => hd (ψ n) s t x)

end Pairing

end Kondo
