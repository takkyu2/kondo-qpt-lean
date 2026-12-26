module

public import Kondo.DirectR

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {T b d m : ℝ}

def FreeModes (J : V → V → ℝ) (U : Matrix V V ℝ) (e : V → ℝ) : Prop :=
  Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ oneBody J * U = U * diagonal e

def bandLoss (U : Matrix V V ℝ) (e : V → ℝ) (b ρ m : ℝ) (j : V) :=
  max (Flow.cost b ρ m e (U j)) (Flow.cost b ρ m (-e) (U j))

def FreeEstimate (ω : Op V →ₗ[ℝ] ℝ) (J : V → V → ℝ) (η : V → ℝ)
    (g u d b ρ : ℝ) (U : Matrix V V ℝ) (e : V → ℝ) : Prop :=
  Direct ω J η g u d (((3:ℕ):ℝ)*g/((4:ℕ):ℝ)+u/((2:ℕ):ℝ)) (g+u/((4:ℕ):ℝ)) (bandLoss U e b ρ (((3:ℕ):ℝ)*g/((4:ℕ):ℝ)+u/((2:ℕ):ℝ))) ∧
  ((∀ i, bandLoss U e b ρ (((3:ℕ):ℝ)*g/((4:ℕ):ℝ)+u/((2:ℕ):ℝ)) i ≤ 1/((10000:ℕ):ℝ)) →
    Direct ω J η g u d (g*(((7:ℕ):ℝ)/((16:ℕ):ℝ))+u/((2:ℕ):ℝ)) (g*(((519:ℕ):ℝ)/((1000:ℕ):ℝ))+u/((4:ℕ):ℝ)) (bandLoss U e b ρ (g*(((7:ℕ):ℝ)/((16:ℕ):ℝ))+u/((2:ℕ):ℝ))))

theorem modes_exist (J : V → V → ℝ) (hj : ∀ i j, J i j = J j i) :
    ∃ U e, FreeModes J U e := by
  obtain ⟨E⟩ := bare_modes hj
  exact ⟨E.U,E.e,E.left,E.right,E.eigen⟩

theorem direct_grand (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u d b ρ T : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (hd : 0 < d) (ht : 0 ≤ T) (htd : T ≤ d/2)
    (hb : 0 ≤ b) (hbt : 2*b*T ≤ 1) (U : Matrix V V ℝ) (e : V → ℝ)
    (hE : FreeModes J U e) (L : Levels (H o J g u)) :
    FreeEstimate (L.equilibrium T) J η g u d b ρ U e := by
  let E : Levels (oneBody J) := ⟨U,e,hE.1,hE.2.1,hE.2.2⟩
  have h (m k : ℝ) := L.direct E ρ ho hj hp (H_eom ho) (plus_H o J g u)
    (pair_H ho hj hp g u) hg hu ht hd htd hb hbt (m := m) (k := k)
  exact ⟨h _ _ (line_norm L T ho hg hu),
    fun hr => h _ _ (line_upgrade L E ρ ho hj hp hg hu ht hb hbt hr)⟩

theorem direct_ground (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u d b ρ : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) (hd : 0 < d) (hb : 0 ≤ b)
    (U : Matrix V V ℝ) (e : V → ℝ) (hE : FreeModes J U e) (ω : Op V →ₗ[ℝ] ℝ)
    (hw : Ground (H o J g u) ω) :
    FreeEstimate ω J η g u d b ρ U e := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u hj)
  have hh := direct_grand o J η g u d b ρ 0 ho hj hp hg.le hu hd le_rfl (half_pos hd).le
    hb (by simp) U e hE L
  rwa [L.at_zero (bipartite_finite o J η g u ho hj hp hc hg hu) hw] at hh

end Kondo
