module

public import Kondo.EdgeGround

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix.Norms.Operator

namespace Kondo

open Pulse Mirror

variable {V : Type} [Fintype V]

def Slab.gaussian (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u a : ℝ) : Prop :=
    let A := H o J g u
    let B := heat ((a/((2:ℕ):ℝ)) • A) 1
    ∃ P : (V → ℝ) → Op V, P 0 = B * B ∧ (∀ v, (P v)ᵀ = P v) ∧
      (∀ v : V → ℝ, HasDerivAt (fun s : ℝ => P (s • v))
        (B * (∑ i, v i • Slab.slab A o a i) * B) 0) ∧
      ∀ f : V → ℝ,
        let v := fun i => η i * ∑ j, J i j ^ 2 * (f i - f j)
        let q := (∑ i, ∑ j, (J i j * (f i - f j))^2) / (((4:ℕ):ℝ)*a^2)
        (∀ n : ℕ, n ≠ 0 → trace (P v ^ n)^2 ≤ Real.exp (((2:ℕ):ℝ)*(n:ℝ)*q) * trace (P 0 ^ n)^2) ∧
        ∀ ω, State ω → |ω (P v)| ≤ Real.exp (q - a * minEnergy A)

theorem pulse_law (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ)
    (g u a : ℝ) (hj : ∀ i j, J i j = J j i) (ha : 0 < a)
    (ht : ∀ {n : ℕ}, n ≠ 0 → ∀ f : V → ℝ,
      let Z := slabTrace o J g u a n
      Z (twist J η f)^2 ≤ Real.exp ((n:ℝ)/a^2 * edges J f / 2) * (Z 0)^2) :
    Slab.gaussian o J η g u a := by
  have hA := H_trans o J g u hj
  simp only [Slab.gaussian,Nat.cast_ofNat]
  refine ⟨slabStep o (H o J g u) a,normalized_zero o hA a,
    fun _ => transfer_symm _ _ _ _,normalized_deriv o hA ha,?_⟩
  intro f
  constructor
  · intro n hn
    have h := ht hn f
    dsimp only [slabTrace] at h
    rw [show (n:ℝ)/a^2 * edges J f / 2 =
        2 * (n:ℝ) * (edges J f/(4*a^2)) by field_simp;ring] at h
    exact h
  intro ω hω
  exact slab_ground o hA ha (twist J η f)
    (d := edges J f) (fun _ hn => ht hn f) hω

/-- Gaussian domination for gradients on the periodic π-flux cube.
The parameter q uses the directed sum. The trace has no charge projector. -/
theorem cube_slab (m : ℕ) (o : Cube m → ℕ) (g u a : ℝ) (ho : Function.Injective o) (ha : 0 < a) :
    Slab.gaussian o (cubeJ m) cubeColor g u a :=
  pulse_law o (cubeJ m) cubeColor g u a cube_symm ha (fun hn f => cube_trace ho g u ha hn f)

theorem panel_slab {m d : ℕ} {o : Panel m d → ℕ} (ho : Function.Injective o)
    (g u : ℝ) {a : ℝ} (ha : 0 < a) (f : Panel m d → ℝ)
    {ω : Op (Panel m d) →ₗ[ℝ] ℝ} (hω : State ω) :
    let A := H o (netJ 0 1) g u
    |ω (slabStep o A a (twist (rail m d) tint f))| ≤
      Real.exp (edges (rail m d) f/(4*a^2) - a * minEnergy A) :=
  slab_ground o (H_trans o _ g u (net_sym 0 1)) ha _
    (fun _ hn => panel_trace ho g u ha hn f) hω

end Kondo
