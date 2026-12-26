module

public import Kondo.ModeTax
public import Kondo.CutGrad

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Readout

variable {V : Type} [Fintype V] {J K U : V → V → ℝ} {η f g v w e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ}

def Modal (K : V → V → ℝ) (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) (δ : ℝ) : Prop :=
  (∃ U e, Eigen K U e) ∧ ∀ U e, Eigen K U e →
    let N := (Fintype.card V : ℝ)
    let D := offMass K/N
    let B := offMoment K η ω
    let s := fun k => mass η ω (U k)
    let r := fun k => load K η ω (U k)
    (∀ k, 0 ≤ e k ∧ 0 ≤ s k ∧ 0 ≤ r k ∧ r k ≤ ((4:ℕ):ℝ)*(B/N)) ∧
    (∑ k, s k) = N/((4:ℕ):ℝ) ∧ (∑ k, (D-e k)*s k) = B ∧ (∑ k, r k) = ((2:ℕ):ℝ)*B ∧
    (∑ k, surplus (e k) (s k) (r k)) ≤ δ ∧
    ∀ w c : V → ℝ, (∀ k, 0 ≤ w k ∧ w k ≤ e k/((2:ℕ):ℝ)) → (∀ k, 0 < c k) →
      ∑ k, w k * s k ≤ δ + ∑ k, price (c k) (e k) (w k/e k) (r k)

theorem modal {D : Type} [Nonempty D] [Nonempty V] {next : V → D → V}
    {o : V → ℕ} {g u d δ : ℝ} (hj : Shell J next)
    (hf : FiniteLaw (H o J g u) η) (hw : Ground (H o J g u) ω) (ho : Function.Injective o)
    (hp : ∀ i, η i * η i = 1) (hd : 0 < d)
    (ht : ∀ F G : V → V → ℝ, ω (gain (freeK J d) η F G) - damage F (freeK J d) η ω -
      ∑ k, fee (freeK J d) (G k) ≤ δ) :
    Modal (freeK J d) η ω δ := by
  have hk := DOS.kernel_symmetric hj.refl d
  have hn := Mirror.freeK_nn hj.refl hd
  have hs (i j : V) : 0 ≤ freeK J d i j * (η i * η j * zz ω i j) :=
    mul_nonneg (hn i j) ((hf.2 ω hw).2 i j).1.le
  have hr := regular hj hk (fun m => Mirror.cov_kernel m.site hj.refl hj.refl m.sq m.hop hd)
  refine ⟨exists_eigen hk,?_⟩
  intro U e he
  simp only [Nat.cast_ofNat]
  exact ⟨fun k => ⟨he.pos hk hn k,mass_nn hw.1.1 η _,load_nn hs _,
    bound_load hk hw.1.1 hs hp (current_reg hj hf hw ho hp hd)
      ((he.1 k k).trans (ite_eq_left rfl))⟩,
    he.parseval hw.1.1 hp,he.moment hk hr η ω,he.load_trace hk hp ω,
    he.surplus hk hn hw.1.1 hs ht,he.weigh hk hn hs ht⟩

end Readout

end Kondo
