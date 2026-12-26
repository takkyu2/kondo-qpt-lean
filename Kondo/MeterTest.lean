module

public import Kondo.MeterDerivative
public import Kondo.NoiseEquation

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick

variable {I J D V : Type} {C : I → I → ℝ} {G H : List I → ℝ}
  {p : J → I} {a : J → ℝ} {K : J → J → ℝ} {W : List J}
  {r s b m t : ℝ}
 {w v : List I → ℝ}

/-- A symmetric cost that depends on the locations of individual fields.
Auxiliary tags may repeat a location. -/
def Meter (C : I → I → ℝ) (b r : ℝ) (w : List I → ℝ) (G : List I → ℝ) : Prop :=
  ∀ ⦃J : Type⦄ ⦃p : J → I⦄ ⦃a : J → ℝ⦄ ⦃K : J → J → ℝ⦄, Realized C p a K →
    ∀ W : List J, |mix p a K W G| ≤ w (W.map p) * price b r a W

structure Charge (w : List I → ℝ) : Prop where
  init : ∀ A, w [] ≤ w A
  perm : ∀ {A B}, A.Perm B → w A = w B

theorem Gaussian.meter (h : Gaussian C b) (hc : ∀ x y, C y x = -C x y)
    (hs : Skew G) (hw : Charge w) (h0 : |G []| ≤ w [])
    (he : ∀ x, Meter C b r (fun A => w (x::A)*r) (remainder C G x)) :
    Meter C b r w G := by
  intro J p a K hk W
  apply close_step _ (h0.trans (hw.init _)) (h (hk.flow (t := 0) ⟨le_rfl,zero_le_one⟩).drop W)
  apply perm_increase _ _ _ hc hs W hk.1
  intro t ht i A ha
  rw [← price_scale,hw.perm (ha.map p)]
  exact he (p i) (hk.flow ht) A

theorem Meter.mono (hb : 0 ≤ b) (hr : 0 ≤ r) (h : Meter C b r w G) (hl : ∀ A, w A ≤ v A) :
    Meter C b r v G :=
  fun {_ _ _ _} hk W => (h hk W).trans
    (mul_le_mul_of_nonneg_right (hl _) (price_nn hb hr hk.1 W))

theorem Meter.bound (h : Meter C b r w G) (A : List I) :
    |G A| ≤ w A*(b+r)^A.length := by
  have hk : Realized C id (fun _ => 1) (fun _ _ => 0) := by
    refine ⟨fun _ => zero_le_one,Unit,inferInstance,fun _ _ => 0,?_,?_⟩ <;>
      simp [dotProduct]
  simpa only [mix_actual,price,mul_one,weight_const,List.map_id] using h hk A

end Noise

end Kondo
