module

public import Kondo.SignSelect
public import Kondo.SignHeat
public import Kondo.SignRaise
public import Kondo.SignBlockTrace
public import Kondo.SpinWard

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace SpinSign

open Choi Fold Sectors

variable {V S I : Type} [Fintype V] [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
  {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u T x : ℝ}

theorem expectation (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (c : Bool)
    (ha : Preserves (iso (Sectors.relabel o hp.1) A)) :
    0 ≤ gibbs (H o J g u) T c A := by
  have hh := thermal ho hj hp hg hu ht
  have hs := selected o hp.1 c
  have h1 := (((hs.mul hh).mul hs).mul ha).nonneg
  have h2 := (hh.mul hs).nonneg
  simp only [← map_mul,iso_trace] at h1 h2
  rw [gibbs_trace]
  exact div_nonneg h1 h2

theorem pair (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (c : Bool)
    (i j : V) : 0 ≤ η i * η j * zz (gibbs (H o J g u) T c) i j := by
  let ω := gibbs (H o J g u) T c
  have hm : 0 ≤ ω (((-η i) • atSite i raiseS) * ((-η j) • atSite j raiseSᵀ)) := by
    apply expectation ho hj hp hg hu ht c
    rw [map_mul,up,down]
    exact (toggle_pos i true).mul (toggle_pos j false)
  have hn : 0 ≤ ω (((-η i) • atSite i raiseSᵀ) * ((-η j) • atSite j raiseS)) := by
    apply expectation ho hj hp hg hu ht c
    rw [map_mul,down,up]
    exact (toggle_pos i false).mul (toggle_pos j true)
  have he : ω (spinPair i j) = 3 * zz ω i j := (thermal_rotation o J g u T c).pair i j
  rw [spinPair,Nat.cast_ofNat,map_add,map_smul,smul_eq_mul,map_add,zz] at he
  simp only [smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul] at hm hn
  change 0 ≤ η i * η j * ω (atSite i locZ * atSite j locZ)
  linarith only [congrArg (fun x => η i * η j * x) he,hm,hn]


end SpinSign

end Kondo
