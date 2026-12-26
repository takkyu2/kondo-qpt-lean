module

public import Kondo.PairCompact
public import Kondo.PairSpace
public import Kondo.Transfer

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pairing

open Plane

variable {L : ℕ} {g u a k ε : ℝ} {d : Axis}
  {I D V : Type} [Fintype I] [Fintype D] [Fintype V] {p : I → V} {q : D → V}

variable {W : Site → Site → ℝ} {B : Plane.Table} {φ : ℕ → ℕ}
  {ω : ∀ n, Op (Honey n) →ₗ[ℝ] ℝ}

theorem close (hg : 0 < g) (hg' : g ≤ 1) (ha : 0 < a) (hl : a ≤ 1/512)
    (hw : ∀ L, Ground (H (ordering _) (honeyJ L) g 0) (ω L))
    (hφ : Tendsto φ atTop atTop)
    (hw' : ∀ i j, Tendsto (fun n => zz (ω (φ n)) (honeyMod (φ n) i) (honeyMod (φ n) j))
      atTop (𝓝 (W i j)))
    (h : ∀ s t x, Tendsto (fun n => record (φ n) g a (ω (φ n)) s t x) atTop (𝓝 (B s t x))) :
    Close (table W) B (605250*a) := by
  intro s t x
  rw [abs_sub_comm]
  apply le_of_tendsto ((h s t x).sub
    ((hw' (s,x) (t,0)).const_mul (honeySign (s,x)*honeySign (t,0)))).abs
  filter_upwards [hφ.eventually (late hg hg' ha hl (show 0 < (1:ℝ) by norm_num)
    (show 0 < (1:ℝ) by norm_num))] with n hn
  exact endpoint (hn _ (hw (φ n))).1 s t x

end Pairing

end Kondo
