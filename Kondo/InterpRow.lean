module

public import Kondo.InterpTest
public import Kondo.InterpGain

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

theorem row_sum (h : DOS.WeakBox J g ℓ)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hr : ∀ i j, R i j = R j i) (hR : ∀ i, ∑ j, |R i j| ≤ 100)
    (F : I → V → ℝ) (i : V) :
    incidence (adjusted (freeK J (g/20)) R η F) η i ≤ 100 := by
  let K := freeK J (g/20)
  let D := adjusted K R η F
  have hn (i j : V) : 0 ≤ K i j := (cutoff_kernel hj hp h.mid.1).2.1 i j
  have hk (i j : V) : K i j = K j i := DOS.kernel_symmetric hj _ i j
  have hh : ∑ j, (K j i + (2/3:ℝ)*|R i j|)/2 ≤ 50 := by
    rw [← Finset.sum_div,sum_add_distrib,← Finset.mul_sum]
    change (kernelNorm J (g/20) i + _)/2 ≤ _
    linarith only [h.ker i,hR i]
  rw [incidence]
  refine (add_le_add ((sum_le_sum ?_).trans hh)
    ((sum_le_sum ?_).trans hh)).trans (by norm_num)
  · intro j _
    rw [row_abs hp.1]
    have hb := adjusted_abs (hn j i) F η R
    rw [hr j i] at hb
    exact div_le_div_of_nonneg_right hb (by norm_num)
  intro j _
  rw [row_abs hp.1,← hk i j]
  exact div_le_div_of_nonneg_right (adjusted_abs (hn i j) F η R) (by norm_num)

theorem cube (m : ℕ) (hg : 0 < g) (hg' : g ≤ 1/2^22) (ht : 0 < T) (htg : T ≤ g/40)
    {R : Cube m → Cube m → ℝ} {F G : I → Cube m → ℝ}
    (hr : ∀ i j, R i j = R j i) (hR : ∀ i, ∑ j, |R i j| ≤ 100)
    (hh : Test (freeK (cubeJ m) (g/20)) R cubeColor F G (T/g^2)) :
    let K := freeK (cubeJ m) (g/20)
    let ω := gibbs (H (ordering _) (cubeJ m) g 0) T false
    form R cubeColor ω ≤
      Readout.damage F K cubeColor ω + (∑ k, Readout.fee K (G k)) +
      0.05328*(Fintype.card (Cube m):ℝ)*exchangeErrorScale g := by
  have h := DOS.cube_weak m (DOS.small hg hg')
  dsimp only
  rw [hh]
  exact transfer h (ordering_injective _) cube_symm (cube_bip m) ht htg
    (row_sum h cube_symm (cube_bip m) hr hR F)
    (measured (DOS.kernel_symmetric cube_symm _) hh)
    (Thermo.cube m h.mid.1 (by positivity))

end Interpolate

end Kondo
