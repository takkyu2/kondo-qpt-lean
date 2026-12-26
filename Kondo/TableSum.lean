module

public import Kondo.TableRec
public import Kondo.CeilResponse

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

theorem factor_trace (o : V → ℕ) (J : V → V → ℝ) (T : ℝ) (π : X → V) (τ : X → ℝ)
    (G : X → Dir → ℝ) (φ : X → ℝ) (x : X) (Y : Op V) (W : List (Field X)) (U : V → Mono) :
    let ω := gibbs (kinetic o J) T false
    ω (Y * factorMat o J π τ G φ x * (evalWord o J π τ W * packet U)) =
      ω (Y * (evalWord o J π τ W * packet U)) +
      (φ x * ω (Y * (evalWord o J π τ W * packet (attach π x none U))) +
        ∑ a, G x a * ∑ b, sg (axis a) b * ω
          (Y * (evalWord o J π τ (legPair x a b ++ W) * packet (attach π x (some a) U)))) := by
  intro ω
  rw [mul_assoc,factorMat]
  simp only [add_mul,one_mul,Finset.sum_mul,smul_mul_assoc,mul_add,Finset.mul_sum,mul_smul_comm,
    map_add,map_smul,map_sum,smul_eq_mul,eval_vertex,eval_attach _ _ _ _ _ _ _ none]

theorem table_eq (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (E : Levels (oneBody J)) (L : X → X → ℝ) (U : V → Mono)
    (hz : z.Pairwise (earlier π τ)) (hn : z.Nodup) (hw : Ordered π τ z W) :
    sumState z G φ (freeGrid π τ E T) L (history π z U) (W.map whole) =
    gibbs (kinetic o J) T false
      (backwards (factorMat o J π τ G φ) z * (evalWord o J π τ W * packet U)) := by
  induction z generalizing W U with
  | nil =>
    rw [show backwards (factorMat o J π τ G φ) [] = 1 by simp [backwards],one_mul,
      separate hj ht U (show neutral (evalWord o J π τ W) from neutral_prod o J (W.map (stamp π τ)))]
    change packetTrace U * Wick.pf (mixed (freeGrid π τ E T) L) (W.map whole) = _
    rw [grid_pf ho hj ht E L hw.even hw.order]
  | cons x z ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp hn
    have hq := (List.pairwise_cons.mp hz).2
    rw [table_cons hx,backwards_cons,factor_trace,ih U hq hd hw.tail,
      ih (attach π x none U) hq hd hw.tail]
    refine congrArg (_ + ·) (congrArg (_ + ·) (sum_congr rfl fun a _ => ?_))
    refine congrArg (_ * ·) (sum_congr rfl fun b _ => ?_)
    exact congrArg (_ * ·) (ih _ hq hd (hw.pair hz (flip (axis a) b) b))

end Gas

end Kondo
