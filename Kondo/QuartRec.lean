module

public import Kondo.QuartVanish

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype V] {π : X → V} {τ : X → ℝ}
  {o : V → ℕ} {J : V → V → ℝ} {T : ℝ} {z : List X} {W : List (Field X)} {x : X}
  {E : Levels (oneBody J)} {L : X → X → ℝ}
variable {G : X → Dir → ℝ} {φ : X → ℝ} {U : V → Mono} {u : ℝ}

omit [Fintype V] in
theorem series_cons {F : X → X → ℝ} (x : X) (z : List X) (f : Obs X) :
    series (x::z) G φ F L u f =
      vertex u x (((input G φ).layer x (series z G φ F L u)) f) := by
  have h : SkewState (sumState z G φ F L) :=
    (input G φ).skew_build _ (mixed_skew F L) z
  change dress u (x::z) (((input G φ).layer x (sumState z G φ F L)) f) = _
  rw [dress_cons]
  simp only [series,Data.layer_at,LinearMap.add_apply,Data.put_at,LinearMap.comp_apply,
    map_add,map_sum,map_smul,dress_pair _ _ _ (h _)]

def bundle (π : X → V) (x : X) (z : List X) (G : X → Dir → ℝ) (φ : X → ℝ)
    (F L : X → X → ℝ) (u : ℝ) (U : V → Mono) (W : List (Field X)) :=
  vertex u x (series z G φ F L u (history π z U)) (W.map whole)

theorem bundle_eq {F : X → X → ℝ} (x : X) (U : V → Mono) (W : List (Field X)) :
    bundle π x z G φ F L u U W =
      let R := fun Y : List (Field X) => series z G φ F L u (history π z U) (Y.map whole)
      R W + u/2 * (R (countPair x true ++ W) + R (countPair x false ++ W)) +
        coeff u * R (quartet x ++ W) := by
  rw [bundle,vertex_at (series_skew _ _ _ _ _ _ _)]
  simp only [List.map_append]

theorem expansion {F : X → X → ℝ} (hx : x ∉ z) (U : V → Mono) (W : List (Field X)) :
    series (x::z) G φ F L u (history π (x::z) U) (W.map whole) =
    bundle π x z G φ F L u U W +
    (φ x * bundle π x z G φ F L u (attach π x none U) W +
      ∑ a, G x a * ∑ b, sg (axis a) b * series z G φ F L u
        (history π z (attach π x (some a) U)) ((legPair x a b ++ W).map whole)) := by
  let R := series z G φ F L u
  have h : SkewState R := series_skew _ _ _ _ _ _
  have he : R (history π (x::z) U) = R (history π z U) := by
    simp only [R,series,sumState,LinearMap.comp_apply,build_history _ _ _ _ hx]
  have ha (m : Mark) : R (addAt x m (history π (x::z) U)) = R (history π z (attach π x m U)) := by
    simp only [R,series,sumState,LinearMap.comp_apply,build_added _ _ _ _ hx]
  rw [series_cons,Data.layer_at,LinearMap.add_apply,input_put]
  change vertex u x (R _ + (φ x • R _ + vertexOp G x R _)) _ = _
  rw [he,ha,map_add,map_add,map_smul,Pi.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  suffices vertex u x (vertexOp G x R (history π (x::z) U)) (W.map whole) =
      ∑ a, G x a * ∑ b, sg (axis a) b * R (history π z (attach π x (some a) U))
        ((legPair x a b ++ W).map whole) by rw [this]; rfl
  simp only [vertexOp,LinearMap.sum_apply,LinearMap.smul_apply,move,LinearMap.coe_mk,
    AddHom.coe_mk,LinearMap.comp_apply,map_sum,map_smul,ha]
  unfold vertex
  simp only [poly_pair _ _ _ _ (h _),Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,
    ← Finset.mul_sum]
  refine sum_congr rfl fun a _ => congrArg (_ * ·) ?_
  simpa only [vertex,legPair,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.map_append,dart,prependPair_at] using vertex_cross
      (h (history π z (attach π x (some a) U))) u x a (W.map whole)

end Gas.Hub

end Kondo
