module

public import Kondo.CubeWarm
public import Kondo.WalkTests
public import Kondo.BasisLap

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

theorem input (hj : ∀ i j, J i j = J j i) (h : Slab.thermal o J η A a T)
    (he : Readout.Eigen (fun i j => J i j ^ 2) P q) (k : V) :
    let ω := gibbs A T false
    let B := M (fun i => η i * P k i)
    let Z := mixed (signal A o a η ω) (P k) (P k)
    (q k * Z)^2 ≤ (1/(2*a)+48*a)*q k*(dirichlet A ω B + 2*T*ω (B^2)) := by
  intro ω B Z
  have ht := (h (P k) B (M_trans _)).2
  have hh := he.energy (fun i j => by rw [hj i j]) k
  simp only [he.2.2,mul_pow,hh,Nat.cast_ofNat] at ht
  have hi : ∑ i, (η i * (q k * P k i)) • Slab.slab A o a i =
      q k • Pulse.plane A o a (fun i => η i * P k i) := by
    simp only [Pulse.plane,Finset.smul_sum,smul_smul,mul_left_comm (η _) (q k)]
  rw [hi,smul_mul_assoc,map_smul,smul_eq_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  unfold Z
  rw [detect,mul_neg,neg_sq]
  exact ht

theorem normalized (hp : ∀ i, η i*η i = 1) (he : Readout.Eigen K P q) (k : V) :
    ∑ i, (η i * P k i)^2 = 1 := by
  simp only [sq,mul_mul_mul_comm (η _) _ (η _),hp,one_mul,he.1,↓reduceIte]

end Cold

end Kondo
