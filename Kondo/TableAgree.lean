module

public import Kondo.TableHistory

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {X P I M : Type} [Fintype M] {z : List X} {x : X}

def restricts (z : List X) (b : Config X P) := ∀ y, y ∉ z → b y = none

theorem Data.agree (d : Data X P I M) (C : I → I → ℝ) {f g : Test X P}
    (h : ∀ b, restricts z b → f b = g b) :
    d.build C z f = d.build C z g := by
  induction z generalizing f g with
  | nil =>
    have he := h (blank X P) (fun _ _ => rfl)
    simp only [build_nil,vacuum,LinearMap.coe_mk,AddHom.coe_mk,he]
  | cons x z ih =>
    have ht : d.build C z f = d.build C z g :=
      ih fun b hb => h b (fun y hy => hb y fun hm => hy (List.mem_cons_of_mem _ hm))
    rw [build_cons,layer_at,LinearMap.add_apply,LinearMap.add_apply,ht,put_at,put_at]
    refine congrArg (_ + ·) (sum_congr rfl fun m _ => ?_)
    have he : d.build C z (addAt x (d.mark m) f) = d.build C z (addAt x (d.mark m) g) := by
      apply ih
      intro b hb
      rw [addAt_apply,addAt_apply]
      split
      · apply h
        intro y hy
        have hh := not_or.mp (mt List.mem_cons.mpr hy)
        rw [Function.update_of_ne hh.1,hb y hh.2]
      rfl
    rw [he]

variable {V : Type} [Fintype V]

omit [Fintype M] [Fintype V] in
theorem collect_congr {π : X → V} {b c : Config X Mark}
    (h : ∀ x ∈ z, b x = c x) (U : V → Mono) : collect π z b U = collect π z c U := by
  funext i
  exact collect_local rfl (fun y hy _ => h y hy)

omit [Fintype M] in
theorem build_history (d : Data X Mark I Vertex) (C : I → I → ℝ) (π : X → V)
    (U : V → Mono) (hx : x ∉ z) :
    d.build C z (history π (x::z) U) = d.build C z (history π z U) := by
  apply Data.agree
  intro b hb
  simp only [history,collect,List.foldl_cons,attachSlot,hb x hx]

omit [Fintype M] in
theorem build_added (d : Data X Mark I Vertex) (C : I → I → ℝ) (π : X → V)
    (U : V → Mono) (hx : x ∉ z) (m : Mark) :
    d.build C z (addAt x m (history π (x::z) U)) =
      d.build C z (history π z (attach π x m U)) := by
  apply Data.agree
  intro b hb
  rw [addAt_apply,ite_eq_left (hb x hx),history,history]
  have he : attachSlot π (Function.update b x (some m)) U x = attach π x m U := by
    simp [attachSlot]
  change packetTrace (collect π z _ (attachSlot π _ U x)) = _
  rw [he,collect_congr (c := b) (fun y hy =>
    Function.update_of_ne (show y ≠ x from fun e => hx (e ▸ hy)) _ _)]

end Gas

end Kondo
