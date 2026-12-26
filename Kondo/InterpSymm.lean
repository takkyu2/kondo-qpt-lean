module

public import Kondo.ProbeFree

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Interpolate

open Thermo Kondo.Path Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K R : V → V → ℝ} {η : V → ℝ}
  {A B D X Y : Op V} {ω : Op V →ₗ[ℝ] ℝ}
  {g u a b c d r s t T ℓ : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

open FilterSpin
variable {I : Type} [Fintype I] {F G : I → V → ℝ}

theorem iso_state (K : V → V → ℝ) (η : V → ℝ) (ht : 0 < T) :
    Isotropic (gibbs (rkky K η) T false) := by
  obtain ⟨L⟩ := Levels.exists_of_symm (rkky_trans K η)
  rw [L.grand_eq ht]
  exact L.central T (comm_eq.mp (rkky_comm K η spinPair_plus))

def Matches (R : V → V → ℝ) (η : V → ℝ) (B : Op V) :=
  ∀ ω : Op V →ₗ[ℝ] ℝ, Isotropic ω → ω (rkky R η) = ω B

theorem Matches.free_le (h : Matches R η B) (hb : Bᵀ = B) (ht : 0 < T) :
    free B T ≤ free (rkky R η) T := by
  have hh := tangent (rkky_trans R η) hb ht
  simpa only [map_sub,h _ (iso_state R η ht),sub_self,add_zero] using hh

theorem Matches.spin (h : Matches R η (tuned K η F G T)) (ht : 0 < T)
    (hc : ∀ f, free (rkky K η) T ≤ free (bentSpin K η f) T) :
    free (rkky K η) T ≤ free (rkky R η) T + ∑ k, Readout.fee K (G k) :=
  (FilterSpin.estimate F G ht hc).trans
    (add_le_add_left (h.free_le (tuned_symm F G _ _ _) ht) _)

theorem Matches.value (h : Matches R η (tuned K η F G T)) (hi : Isotropic ω)
    (hk : ∀ i j, K i j = K j i) :
    ω (rkky R η) = ω (rkky K η) + Readout.damage F K η ω -
      ω (Readout.gain K η F G) + T/2*ω (budget η F) := by
  rw [h ω hi,tuned,map_add,map_smul,smul_eq_mul,map_sub,Readout.energy_change hk hi]

end Interpolate

end Kondo
