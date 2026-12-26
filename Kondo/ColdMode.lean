module

public import Kondo.ColdRoot
public import Kondo.ColdSum
public import Kondo.InterpUnder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Cold

open Diffusion

variable {V : Type} [Fintype V] {o : V → ℕ} {J K P : V → V → ℝ} {η q w f : V → ℝ}
  {A B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {X Y : Matrix V V ℝ}
  {a b c d s r z g T : ℝ}

theorem mode [dv : DecidableEq V] (hj : ∀ i j, J i j = J j i)
    (hp : ∀ i, η i * η i = 1) (hg : 0 < g) (ht : 0 < T) (ht' : T ≤ g^2/160)
    (ha : 0 < a) (hr : 1/(2*a)+48*a ≤ 701) (hc : 0.112 ≤ c)
    (hm : MixedLaw o J η g 0.094 11.6 (gibbs (H o J g 0) T false))
    (hs : Slab.thermal o J η (H o J g 0) a T)
    (he : Readout.Eigen (fun i j => J i j ^ 2) P q)
    (k : V) (hq : 0 < q k) {u : ℝ} (hu : |u| ≤ 1) :
    let ω := gibbs (H o J g 0) T false
    let X := scaled (H o J g 0) o a g η ω
    u * mixed X (P k) (P k) ≤ c/2*(u^2*Readout.mass η ω (P k)) + (0.4+42/q k) := by
  have hi := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i = j))
  subst dv
  intro ω X
  have hw : State ω := FilterSpin.grand_state (H_trans o J g 0 hj) ht
  have hn := Readout.mass_nn hw η (P k)
  have hd := hm.2.2.1 (fun i => η i * P k i)
  rw [normalized hp he,mul_one] at hd
  have hz := input hj hs he k
  have hb : M (fun i => η i * P k i) = Readout.dir η (P k) := by
    unfold Readout.dir
    congr 1
    funext i
    rw [mul_comm]
  dsimp only at hz
  rw [hb,sq (Readout.dir _ _)] at hz
  rw [hb] at hd
  unfold X scaled
  rw [mixed,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [← add_assoc]
  exact absorb hq hu (square_bound hg ht' hq hn hd (by positivity) hr hz) hn hc

end Cold

end Kondo
