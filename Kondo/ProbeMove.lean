module

public import Kondo.ProbeTransport
public import Kondo.ProbeSum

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

open Growth
variable {o : V → ℕ} {J : V → V → ℝ} {η f : V → ℝ} {i j : V}
  {g u δ : ℝ} {n m : ℕ} {R U : Finset V}

open Pulse
variable (π : Motion J)

def moved (π : Motion J) (f : V → ℝ) := f ∘ π.site.symm

omit [Fintype V] in
theorem at_move (f : V → ℝ) (i : V) : moved π f (π.site i) = f i := by simp [moved]

theorem plane_move (p : Mild o J g u a) (hπ : ∀ i, π.sign i = 1) (v : V → ℝ) :
    π.act o (plane (H o J g u) o a v) = plane (H o J g u) o a (moved π v) := by
  rw [plane,plane,← Equiv.sum_comp π.site (fun i => moved π v i •
    Slab.slab (H o J g u) o a i)]
  simp only [map_sum,map_smul,at_move,slab_shift π p hπ]

theorem spin_move (ho : Function.Injective o) (f : V → ℝ) :
    π.act o (M f) = M (moved π f) := by
  rw [M,M,← Equiv.sum_comp π.site (fun i => moved π f i • atSite i locZ)]
  simp only [map_sum,map_smul,at_move,π.on_site ho _ z_even]

theorem moves_test (p : Mild o J g u a) (hπ : ∀ i, π.sign i = 1)
    {d : ℝ} (hi : Insulator (H o J g u) d 0) (hw : Ground (H o J g u) ω) (v f : V → ℝ) :
    test (H o J g u) o a ω (moved π v) (moved π f) = test (H o J g u) o a ω v f := by
  have hm (A : Op V) : ω (π.act o A) = ω A := by
    obtain ⟨_,_,_,_,_,_,_,_,uniq,_⟩ := hi
    exact DFunLike.congr_fun ((uniq _ (π.ground p.inj hw)).trans (uniq _ hw).symm) A
  unfold test dirichlet
  simp only [← plane_move π p hπ,← spin_move π p.inj,← map_mul,hm]
  have ht := hm (comm (M f) (comm (H o J g u) (M f)))
  simp only [comm,map_sub,map_mul,π.on_H p.inj] at ht ⊢
  rw [ht]

end Probe

end Kondo
