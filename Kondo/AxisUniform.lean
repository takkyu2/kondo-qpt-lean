module

public import Kondo.AxisSecond

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Axis

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d r t : ℝ} {u a z c w : ℂ}


open Readout

theorem transport (hd : Size L d) (i : Honey L) :
    ∃ e : Equiv.Perm (Honey L), ∀ j,
      links (freeK (honeyJ L) d) i (e j) = links (freeK (honeyJ L) d) (true,0) j := by
  obtain ⟨m,hm⟩ := (honey_shell L).nodes (true,0) i
  refine ⟨m.site,fun j => ?_⟩
  rw [← hm,links,links,EmbeddingLike.apply_eq_iff_eq,
    Mirror.cov_kernel m.site honey_symm honey_symm m.sq m.hop hd.pos]

theorem uniform (hd : Size L d) (i : Honey L) :
    let K := freeK (honeyJ L) d
    (∑ j, links K i j ^ 2) ≤ 0.081*Infra.count K^2 ∧
    ∀ j, links K i j ≤ 0.148*Infra.count K := by
  obtain ⟨e,he⟩ := transport hd i
  dsimp only
  constructor
  · rw [← Equiv.sum_comp e (fun j => links (freeK (honeyJ L) d) i j ^ 2)]
    simp only [he]
    exact second hd
  intro j
  obtain ⟨k,rfl⟩ := e.surjective j
  rw [he]
  linarith only [(one_link hd k).1,(Radial.parameters hd).2.2.2.2.2.1]

end Axis

end Kondo
