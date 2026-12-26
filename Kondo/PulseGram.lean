module

public import Kondo.PulseBracket
public import Kondo.PulseCone

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology Set NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi

variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype T]

theorem eval_exp (X : A → A → Duo I) (a b : A) : exp X a b = exp (X a b) := by
  exact (congrFun (Pi.coe_exp X a) b).trans (Pi.coe_exp (X a) b)

theorem factor (U J : T → Matrix I I ℝ) (L : A → Matrix I I ℝ)
    (P : A → A → Duo I) (hp : Choi.Good P)
    (h0 : ∀ a b, (∑ i, U i ⊗ₖ U i)*P a b = 0)
    (hu : ∀ i j, U i * U j = -(U j * U i))
    (hc : ∀ i j, U i * J j = -(J j * U i))
    (hl : ∀ a i, U i*L a-L a*U i = J i) {t : ℝ} (ht : 0 < t) :
    ∃ R : A → A → Duo I, Choi.Good R ∧ ∀ a b,
      exp (t • (drift (L a) (L b) + ∑ i, J i ⊗ₖ J i))*P a b =
        exp (t⁻¹ • (∑ i, U i ⊗ₖ U i)) * R a b := by
  let D : A → A → Duo I := fun _ _ => ∑ i, U i ⊗ₖ U i
  let B : A → A → Duo I := fun _ _ => ∑ i, (J i ⊗ₖ U i + U i ⊗ₖ J i)
  let F : A → A → Duo I := fun a b => drift (L a) (L b) + ∑ i, J i ⊗ₖ J i
  have h1 : D * F - F * D = B := funext fun a => funext fun b => bracket hc (hl a) (hl b)
  have h2 : Commute D B := funext fun _ => funext fun _ => (two hc hu).eq
  have h3 : D*P = 0 := funext fun a => funext (h0 a)
  have : ProperSpace (A → A → Duo I) := FiniteDimensional.proper ℝ _
  have hm (x s : ℝ) (hs : 0 ≤ s) (Y : A → A → Duo I) (hy : Choi.Good Y) :
      Choi.Good (exp (s • (F - x • B + x^2 • D))*Y) := by
    have he : Choi.Good (exp (s • (F - x • B + x^2 • D))) := by
      have hr : exp (s • (F - x • B + x^2 • D)) =
          fun a b => exp (s • (drift (L a) (L b) +
          ∑ i, (J i - x • U i) ⊗ₖ (J i - x • U i))) := by
        funext a b
        rw [eval_exp]
        change exp (s • (F a b - x • B a b + x^2 • D a b)) = _
        dsimp only [F,B,D]
        rw [square]
      rw [hr]
      exact good_step L (fun i => J i - x • U i) hs
    exact he.mul hy
  obtain ⟨R,hR,he⟩ := extract h1 h2 h3 ht closed hp hm
  refine ⟨R,hR,fun a b => ?_⟩
  have hk := congrFun (congrFun he a) b
  change exp (t • F) a b * P a b = exp (t⁻¹ • D) a b * R a b at hk
  rw [eval_exp,eval_exp] at hk
  exact hk

end Pulse

end Kondo
