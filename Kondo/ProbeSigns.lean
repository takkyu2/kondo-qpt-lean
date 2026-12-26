module

public import Kondo.ProbeGate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Probe

open Kondo.Flow Polymer

variable {V I : Type} [Fintype V] {A B C D S X P H' : Op V}
  {a b t d k q : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

namespace Gate

variable {G : Gate V}

theorem fixes.add (hp : G.fixes P) (hx : G.fixes X) : G.fixes (P+X) :=
  ⟨hp.1.add_right hx.1,hp.2.add_right hx.2⟩
theorem fixes.sub (hp : G.fixes P) (hx : G.fixes X) : G.fixes (P-X) :=
  ⟨hp.1.sub_right hx.1,hp.2.sub_right hx.2⟩
theorem fixes.mul (hp : G.fixes P) (hx : G.fixes X) : G.fixes (P*X) :=
  ⟨hp.1.mul_right hx.1,hp.2.mul_right hx.2⟩
theorem fixes.scale (hp : G.fixes P) (t : ℝ) : G.fixes (t • P) :=
  ⟨hp.1.smul_right _,hp.2.smul_right _⟩

theorem fixes.sum {s : Finset I} {F : I → Op V} (h : ∀ i ∈ s, G.fixes (F i)) :
    G.fixes (∑ i ∈ s, F i) :=
  ⟨Commute.sum_right _ _ _ fun i hi => (h i hi).1,Commute.sum_right _ _ _ fun i hi => (h i hi).2⟩

theorem fixes.net {L : Gate V} (hc : G.fixes L.C) (hs : G.fixes L.S)
    (hd : G.fixes D) (hx : G.fixes X) (hl : L.fixes (A-D)) : G.fixes (L.net A X) := by
  rw [Gate.net,L.tax_of hl]
  exact (((hc.mul hx).mul hs).add ((hs.mul hx).mul hc)).sub
    ((((hc.mul hd).mul hc).add ((hs.mul hd).mul hs)).sub hd)

end Gate

def sign (s : Bool) : ℝ := if s then 1 else -1

def signed (X : I → Op V) (s : Finset I) (w : I → Bool) :=
  ∑ i ∈ s, sign (w i) • X i

omit [Fintype V] in
theorem tagged (X : I → Op V) (w : I → Bool) {s : Finset I} {i : I} (hi : i ∉ s) (r : Bool) :
    signed X (insert i s) (Function.update w i r) = sign r • X i + signed X s w := by
  rw [signed,sum_insert hi,Function.update_self,signed]
  exact congrArg (_ + ·) (sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)])

end Probe

end Kondo
