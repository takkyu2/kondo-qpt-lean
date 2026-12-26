module

public import Kondo.TableMatrix
public import Kondo.TableAgree

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {X V : Type} [Fintype V] {π : X → V} {τ : X → ℝ}
  {o : V → ℕ} {J : V → V → ℝ} {T : ℝ} {z : List X} {W : List (Field X)} {x : X}
  {E : Levels (oneBody J)} {L : X → X → ℝ}
variable {G : X → Dir → ℝ} {φ : X → ℝ} {U : V → Mono}

theorem table_cons {F : X → X → ℝ} (hx : x ∉ z) (U : V → Mono) (W : List (Field X)) :
    sumState (x::z) G φ F L (history π (x::z) U) (W.map whole) =
    sumState z G φ F L (history π z U) (W.map whole) +
    (φ x * sumState z G φ F L (history π z (attach π x none U)) (W.map whole) +
      ∑ a, G x a * ∑ b, sg (axis a) b * sumState z G φ F L
        (history π z (attach π x (some a) U)) ((legPair x a b ++ W).map whole)) := by
  unfold sumState
  rw [Data.build_cons,Data.layer_at,LinearMap.add_apply,build_history _ _ _ _ hx,
    input_put,Pi.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,vertex_at]
  simp only [build_added _ _ _ _ hx,legPair,List.cons_append,List.nil_append,List.map_cons]

end Gas

end Kondo
