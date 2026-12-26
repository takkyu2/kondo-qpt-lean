module

public import Kondo.NoiseTags
public import Kondo.NoiseIncrease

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

def Test (C : I → I → ℝ) (b r m : ℝ) (G : List I → ℝ) : Prop :=
  ∀ ⦃J : Type⦄ ⦃p : J → I⦄ ⦃a : J → ℝ⦄ ⦃K : J → J → ℝ⦄, Realized C p a K →
    ∀ W : List J, |mix p a K W G| ≤ m * price b r a W

theorem price_scale (b r t : ℝ) (a : J → ℝ) :
    price b r (fun i => t*a i) = price b (t*r) a := by
  unfold price
  congr 1
  funext i
  ring

theorem price_nn (hb : 0 ≤ b) (hr : 0 ≤ r) (ha : ∀ i, 0 ≤ a i) (W : List J) :
    0 ≤ price b r a W :=
  weight_nonneg (fun i => add_nonneg hb (mul_nonneg hr (ha i))) _

theorem close_step {x y z e : ℝ} (h : |x-y*z| ≤ m*(e-t)) (hy : |y| ≤ m) (hz : |z| ≤ t) :
    |x| ≤ m*e := by
  have hh := mul_le_mul hy hz (abs_nonneg _) ((abs_nonneg _).trans hy)
  rw [← abs_mul] at hh
  have hq := (abs_add_le _ _).trans (add_le_add h hh)
  rw [sub_add_cancel] at hq
  exact hq.trans_eq (by ring)

theorem Gaussian.free (h : Gaussian C b) (hs : Skew G)
    (hg : ∀ w, |G w| ≤ m*r^w.length) : Test C b r m G := by
  intro J p a K hk W
  induction W using (measure (fun w : List J => w.length)).wf.induction
      generalizing G m a with
  | _ W ih =>
    apply close_step (y := G []) (z := pf K W) (t := b^W.length)
      _ (by simpa using hg []) (h hk.drop W)
    let Z : I → I → ℝ := fun _ _ => 0
    have hz (x y : I) : Z y x = -Z x y := by simp [Z]
    have hh := increase (b := b) (m := m) (r := r) p a K hz hs W hk.1
    simp only [Z,path_trivial] at hh
    apply hh
    intro t ht x w hw
    have he : remainder (fun _ _ => 0) G x = fun w => G (x::w) := by
      ext u
      rw [remainder,no_cut _ (fun _ _ => rfl),sub_zero]
    rw [he,← price_scale]
    exact ih w (show w.length < W.length by omega) (hs.tail [x])
      (fun u => (hg (x::u)).trans_eq (by rw [List.length_cons,pow_succ'];ring)) (hk.shrink ht)

theorem Gaussian.step (h : Gaussian C b) (hc : ∀ x y, C y x = -C x y)
    (hs : Skew G) (h0 : |G []| ≤ m) (he : ∀ x, Test C b r (m*r) (remainder C G x)) :
    Test C b r m G := by
  intro J p a K hk W
  apply close_step _ h0 (h (hk.flow (t := 0) ⟨le_rfl,zero_le_one⟩).drop W)
  apply increase _ _ _ hc hs W hk.1
  intro t ht x w _
  rw [← price_scale]
  exact he x (hk.flow ht) w

end Noise

end Kondo
