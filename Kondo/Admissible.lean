module

public import Kondo.SlopeWork

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

variable {U : Matrix V V ℝ} {e : V → ℝ} {s ρ m k d : ℝ}

/-- Two available bounds on the source columns, including the extra field a. -/
def ForceChoice (U : Matrix V V ℝ) (e : V → ℝ) (s u a b ρ m k : ℝ) : Prop :=
  (((3:ℕ):ℝ)*s/((4:ℕ):ℝ)+u/((2:ℕ):ℝ) ≤ m ∧ s+u/((4:ℕ):ℝ)+a ≤ k) ∨
  ((∀ i, bandLoss U e b ρ (((3:ℕ):ℝ)*s/((4:ℕ):ℝ)+u/((2:ℕ):ℝ)) i ≤ 1/((10000:ℕ):ℝ)) ∧
    s*(((7:ℕ):ℝ)/((16:ℕ):ℝ))+u/((2:ℕ):ℝ) ≤ m ∧ s*(((519:ℕ):ℝ)/((1000:ℕ):ℝ))+u/((4:ℕ):ℝ)+a ≤ k)

/-- Pointwise upper budget for a total energy derivative. Only free one-body
quantities and the chosen comparison kernel enter this definition. -/
def PathRate (J K : V → V → ℝ) (η : V → ℝ) (g u : ℝ) (U : Matrix V V ℝ)
    (e : V → ℝ) (s v : ℝ) : Prop :=
  ∃ a b ρ d m k : ℝ, 0 ≤ b ∧ 0 < d ∧
    (∀ i, g^2 * ((((5:ℕ):ℝ)/((4:ℕ):ℝ)) * incidence K η i) ≤ a) ∧
    ForceChoice U e s u a b ρ m k ∧
    ((3:ℕ):ℝ) * (∑ i, slopeLoss J K s u d m k (bandLoss U e b ρ m) i) ≤ v

theorem LineBound.raise {L : Levels A} {w : Weights (Config V)} {x y : ℝ}
    (h : LineBound L w o s u x y) (hm : x ≤ m) (hk : y ≤ k) :
    LineBound L w o s u m k :=
  ⟨fun t => (h.1 t).mono hm,fun i t => (h.2 i t).mono hk⟩

theorem aux_direct (L : Levels (H o J s u + B)) (h0 : Extra o η B a)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hb : 0 ≤ b) (hd : 0 < d)
    (hE : FreeModes J U e) (hc : ForceChoice U e s u a b ρ m k) :
    Direct (L.equilibrium 0) J η s u d m k (bandLoss U e b ρ m) := by
  let E : Levels (oneBody J) := ⟨U,e,hE.1,hE.2.1,hE.2.2⟩
  have hr (x y : ℝ) (h : LineBound L (L.eqm 0) o s u x y) :
      Direct (L.equilibrium 0) J η s u d x y (bandLoss U e b ρ x) :=
    L.direct E ρ ho hj hp ((H_eom ho).extend B h0.idle) (h0.plus _ _ _)
      (h0.charge ho hj hp s u) hs hu le_rfl hd (half_pos hd).le hb (by simp) h
  have hw := aux_crude L 0 ho h0 hs hu
  apply hr
  rcases hc with h|⟨h1,h2,h3⟩
  · exact hw.raise h.1 h.2
  exact (aux_sharp L 0 ho h0 hs hu (hr _ _ hw) h1).raise h2 h3

end Kondo
