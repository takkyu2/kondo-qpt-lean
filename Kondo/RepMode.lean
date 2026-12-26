module

public import Kondo.ColdMode

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Rep

open Kondo.Flow

open DOS Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J K R : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {ω : Op V →ₗ[ℝ] ℝ}
  {g u a b c d r s t T ℓ : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

open Cold Diffusion

variable {P : V → V → ℝ} {q : V → ℝ}

theorem mode [dv : DecidableEq V] (hj : ∀ i j, J i j = J j i)
    (hp : ∀ i, η i * η i = 1) (hg : 0 < g) (ht : 0 < T) (ht' : T ≤ g^2/160)
    (ha : 0 < a) (hr : 1/(2*a)+48*a ≤ 701) (hc : 0.112 ≤ c)
    (hm : ∀ f, dirichlet (H o J g u) (gibbs (H o J g u) T false) (M f) ≤
        0.094*g^2*∑ i, f i^2)
    (hs : Slab.thermal o J η (H o J g u) a T)
    (he : Readout.Eigen (fun i j => J i j ^ 2) P q)
    (k : V) (hq : 0 < q k) {v : ℝ} (hu : |v| ≤ 1) :
    let ω := gibbs (H o J g u) T false
    let X := scaled (H o J g u) o a g η ω
    v * mixed X (P k) (P k) ≤ c/2*(v^2*Readout.mass η ω (P k)) + (0.4+42/q k) := by
  have hi := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i = j))
  subst dv
  intro ω X
  have hw : State ω := FilterSpin.grand_state (H_trans o J g u hj) ht
  have hn := Readout.mass_nn hw η (P k)
  have hd := hm (fun i => η i * P k i)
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

end Rep

end Kondo
