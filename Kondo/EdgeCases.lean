module

public import Kondo.EdgeMax
public import Kondo.EdgePanel
public import Kondo.CubeReflect

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Clifford Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {J L : V → V → ℝ} {η f b c : V → ℝ} {σ : W → ℝ}

theorem cube_trace {m : ℕ} {o : Cube m → ℕ} (ho : Function.Injective o)
    (g u : ℝ) {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : n ≠ 0) (f : Cube m → ℝ) :
    let Z := slabTrace o (cubeJ m) g u a n
    Z (twist (cubeJ m) cubeColor f)^2 ≤
      Real.exp ((n:ℝ)/a^2 * edges (cubeJ m) f / 2) * (Z 0)^2 := by
  refine all_edges ho cube_symm (cube_bip m) cube_symm (fun _ _ _ => rfl) ?_ g u ha hn f
  intro i j h
  obtain ⟨D,s,t,p,hw,hk⟩ := cube_cuts i j h
  exact ⟨h,D,s,t,p,hw,hw,hk⟩

theorem panel_trace {m d : ℕ} {o : Panel m d → ℕ} (ho : Function.Injective o)
    (g u : ℝ) {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : n ≠ 0) (f : Panel m d → ℝ) :
    let Z := slabTrace o (netJ 0 1) g u a n
    Z (twist (rail m d) tint f)^2 ≤
      Real.exp ((n:ℝ)/a^2 * edges (rail m d) f / 2) * (Z 0)^2 := by
  exact all_edges ho (net_sym _ _) (net_bip _ _) rail_sym rail_sub rail_tracks g u ha hn f

end Pulse

end Kondo
