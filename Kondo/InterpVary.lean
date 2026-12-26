module

public import Kondo.ThermoTangent
public import Kondo.PathDelta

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

theorem free_cont {H : ℝ → Op V} (h : Continuous H) (hs : ∀ t, (H t)ᵀ = H t) (T : ℝ) :
    Continuous (fun t => free (H t) T) := by
  have hc : Continuous (fun t => heat (H t) T) :=
    exp_continuous.comp (f := fun t => (-1/T) • H t) ((continuous_const (y := -1/T)).smul h)
  let tr : Op V →ₗ[ℝ] ℝ := Matrix.traceLinearMap _ ℝ ℝ
  have hh : Continuous (fun t => trace (heat (H t) T)) :=
    tr.continuous_of_finiteDimensional.comp hc
  exact continuous_const.mul (hh.log fun t => (positive (hs t) T).ne')

theorem vary {P : ℝ → ℝ} (hab : a < b) (ht : 0 < T) (hc : Continuous P)
    (hs : ∀ t, (parabola A B D r t)ᵀ = parabola A B D r t)
    (hv : ∀ t ∈ Set.Icc a b, ∃ v, HasDerivAt P v t ∧
      let ω := gibbs (parabola A B D r t) T false
      |ω B - 2*t*ω D| ≤ v) :
    |free (parabola A B D r b) T - free (parabola A B D r a) T| ≤ P b - P a := by
  have hx := free_cont (H := parabola A B D r) (by unfold parabola;fun_prop) hs T
  apply variation hab _ hc
  · intro t h
    obtain ⟨v,hv',he⟩ := hv t h
    let ω := gibbs (parabola A B D r t) T false
    let E := free (parabola A B D r t) T - ω (parabola A B D r t)
    refine ⟨fun s => ω (parabola A B D r s) + E,_,v,?_,?_,
      (contact_test A B D r t ω).add_const E,hv',he⟩
    · dsimp only [E]; ring
    intro s
    have hh := tangent (hs t) (hs s) ht
    rw [map_sub] at hh
    dsimp only [E,ω]
    linarith only [hh]
  intro p hp
  exact isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) (hx.sub hp).continuousOn

end Interpolate

end Kondo
