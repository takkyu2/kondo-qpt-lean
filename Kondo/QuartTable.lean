module

public import Kondo.QuartOrder
public import Kondo.QuartRec
public import Kondo.TableSum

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

theorem row_trace (o : V → ℕ) (J : V → V → ℝ) (T : ℝ) (π : X → V) (τ : X → ℝ)
    (G : X → Dir → ℝ) (φ : X → ℝ) (u : ℝ) (x : X) (Y : Op V) (W : List (Field X))
    (U : V → Mono) :
    let ω := gibbs (kinetic o J) T false
    let P := sitePoly o J π τ u x
    ω (Y * rowFactor o J π τ G φ u x * (evalWord o J π τ W * packet U)) =
      ω (Y * (P * (evalWord o J π τ W * packet U))) +
      (φ x * ω (Y * (P * (evalWord o J π τ W * packet (attach π x none U)))) +
        ∑ a, G x a * ∑ b, sg (axis a) b * ω
          (Y * (evalWord o J π τ (legPair x a b ++ W) * packet (attach π x (some a) U)))) := by
  intro ω P
  rw [mul_assoc,rowFactor]
  simp only [P,add_mul,Finset.sum_mul,smul_mul_assoc,mul_add,Finset.mul_sum,mul_smul_comm,
    map_add,map_smul,map_sum,smul_eq_mul,eval_vertex,eval_attach _ _ _ _ _ _ _ none,mul_assoc]

theorem bundle_trace (o : V → ℕ) (J : V → V → ℝ) (T : ℝ) (E : Levels (oneBody J))
    (L : X → X → ℝ) (U : V → Mono) (Y : Op V)
    (hz : (x::z).Pairwise (earlier π τ)) (hw : Ordered π τ (x::z) W)
    (ih : ∀ A, Ordered π τ z A →
      series z G φ (freeGrid π τ E T) L u (history π z U) (A.map whole) =
        gibbs (kinetic o J) T false (Y * (evalWord o J π τ A * packet U))) :
    bundle π x z G φ (freeGrid π τ E T) L u U W =
      gibbs (kinetic o J) T false
        (Y * (sitePoly o J π τ u x * (evalWord o J π τ W * packet U))) := by
  have hp (s : Bool) : Ordered π τ z (countPair x s ++ W) := hw.pair hz s s
  rw [bundle_eq]
  dsimp only
  rw [ih W hw.tail,ih _ (hp true),ih _ (hp false),ih _ (ordered_four hw hz)]
  simp only [sitePoly,eval_append,add_mul,one_mul,smul_mul_assoc,mul_add,mul_smul_comm,
    map_add,map_smul,smul_eq_mul,mul_assoc]

theorem table (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (E : Levels (oneBody J)) (L : X → X → ℝ) (U : V → Mono)
    (hz : z.Pairwise (earlier π τ)) (hn : z.Nodup) (hw : Ordered π τ z W) :
    series z G φ (freeGrid π τ E T) L u (history π z U) (W.map whole) =
    gibbs (kinetic o J) T false
      (backwards (rowFactor o J π τ G φ u) z * (evalWord o J π τ W * packet U)) := by
  induction z generalizing W U with
  | nil =>
    rw [show backwards (rowFactor o J π τ G φ u) [] = 1 by simp [backwards],one_mul,
      separate hj ht U (show neutral (evalWord o J π τ W) from neutral_prod o J (W.map (stamp π τ)))]
    change packetTrace U * pf (mixed (freeGrid π τ E T) L) (W.map whole) = _
    rw [grid_pf ho hj ht E L hw.even hw.order]
  | cons x z ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp hn
    have hq := (List.pairwise_cons.mp hz).2
    have hb (P : V → Mono) := bundle_trace o J T E L P _ hz hw
      (fun A hA => ih P hq hd hA)
    rw [expansion hx,backwards_cons,row_trace,hb U,hb (attach π x none U)]
    refine congrArg (_ + ·) (congrArg (_ + ·) (sum_congr rfl fun a _ => ?_))
    refine congrArg (_ * ·) (sum_congr rfl fun b _ => ?_)
    exact congrArg (_ * ·) (ih _ hq hd (hw.pair hz (flip (axis a) b) b))

end Gas.Hub

end Kondo
