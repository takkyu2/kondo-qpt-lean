module

public import Kondo.InterpBound
public import Kondo.InterpSymm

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

theorem transfer (h : DOS.WeakBox J g ℓ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (ht : 0 < T) (htg : T ≤ g/40) (hr : ∀ i, incidence R η i ≤ 100)
    (he : Matches R η (tuned (freeK J (g/20)) η F G (T/g^2)))
    (hc : ∀ f, free (rkky (freeK J (g/20)) η) (T/g^2) ≤
        free (bentSpin (freeK J (g/20)) η f) (T/g^2)) :
    let K := freeK J (g/20)
    let ω := gibbs (H o J g 0) T false
    ω (Readout.gain K η F G) - (T/g^2)/2*ω (budget η F) ≤
      Readout.damage F K η ω + (∑ k, Readout.fee K (G k)) +
      0.05328*(Fintype.card V:ℝ)*exchangeErrorScale g := by
  have hg := h.pos
  have hh := bound h ho hj hp ht htg hr
  have hl := he.spin (by positivity) hc
  have hv := he.value (thermal_rotation o J g 0 T false) (DOS.kernel_symmetric hj _)
  dsimp only at hh ⊢
  linarith only [hh,hl,hv]

end Interpolate

end Kondo
