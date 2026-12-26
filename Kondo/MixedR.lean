module

public import Kondo.LowMix
public import Kondo.Slope
public import Kondo.Translations

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {g u d s : ℝ} {A : Op V}

def crossed (ω : Op V →ₗ[ℝ] ℝ) (x y : V) :=
  ω (atSite x elZ * atSite y locZ)

def spinDrive (ω : Op V →ₗ[ℝ] ℝ) (g u : ℝ) (j y : V) :=
  g * zz ω y j - (((2:ℕ):ℝ)*u) * crossed ω y j

def patchLoss (ω : Op V →ₗ[ℝ] ℝ) (o : V → ℕ) (g : ℝ) (j : V) :=
  patchNorm ω o g j false + patchNorm ω o g j true

theorem cross_eq (ω : Op V →ₗ[ℝ] ℝ) (i j : V) :
    occupationSpin ω i j false - occupationSpin ω i j true = 2 * crossed ω i j := by
  rw [occupationSpin,occupationSpin,crossed,elZ,lift_smul,lift_sub,smul_mul_assoc,
    sub_mul,map_smul,map_sub,smul_eq_mul]
  ring

theorem spinDrive_eq (ω : Op V →ₗ[ℝ] ℝ) (g u : ℝ) (j y : V) :
    fixedPart ω g u j false y - fixedPart ω g u j true y = spinDrive ω g u j y := by
  rw [fixedPart,fixedPart,← map_sub,← sub_mul,← lift_sub,diag_difference,lift_sub,lift_smul,
    lift_smul,sub_mul,smul_mul_assoc,smul_mul_assoc,map_sub,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  rfl

theorem leading_diff (ω : Op V →ₗ[ℝ] ℝ) (g u : ℝ) (i j : V) (J : V → V → ℝ)
    (η : V → ℝ) (d : ℝ) :
    leading J η (fixedPart ω g u j false) d i - leading J η (fixedPart ω g u j true) d i =
      leading J η (spinDrive ω g u j) d i := by
  unfold leading
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by rw [← mul_sub,spinDrive_eq]

def Response (ω : Op V →ₗ[ℝ] ℝ) (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ)
    (g u d m k : ℝ) : Prop :=
  ∀ i j, |crossed ω i j + leading J η (spinDrive ω g u j) d i| ≤
    lossR J d m k i + patchLoss ω o g j * kernelNorm J d i

theorem Levels.response (L : Levels A) {m k T : ℝ} (ho : Function.Injective o)
    (hj : ∀ i j, J i j = J j i) (hb : bipartite J η) (hd : 0 < d) (ht : 0 ≤ T)
    (htd : T ≤ d/2) (he : Eom A o J g u) (hz : total V plus * A = A * total V plus)
    (hl : LineBound L (L.eqm T) o g u m k) :
    Response (L.equilibrium T) o J η g u d m k := by
  intro i j
  have hh (t : Bool) := abs_le.mp (L.occupation_response ho hj hb hd ht htd he i j t
    (L.mean_z T hz j) hl)
  have heq := cross_eq (L.equilibrium T) i j
  have hl' := leading_diff (L.equilibrium T) g u i j J η d
  rw [patchLoss,abs_le]
  constructor <;> linarith [hh false,hh true]

theorem response_grand (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u d T : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hb : bipartite J η)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (hd : 0 < d) (ht : 0 ≤ T) (htd : T ≤ d/2)
    (L : Levels (H o J g u)) :
    Response (L.equilibrium T) o J η g u d (3*g/4+u/2) (g+u/4) := by
  exact L.response ho hj hb hd ht htd (H_eom ho) (plus_H o J g u)
    (line_norm L T ho hg hu)

theorem response_ground (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u d : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hb : bipartite J η)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) (hd : 0 < d) (ω : Op V →ₗ[ℝ] ℝ)
    (hw : Ground (H o J g u) ω) :
    Response ω o J η g u d (3*g/4+u/2) (g+u/4) := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u hj)
  have hh := response_grand o J η g u d 0 ho hj hb hg.le hu hd le_rfl (half_pos hd).le L
  rwa [L.at_zero (bipartite_finite o J η g u ho hj hb hc hg hu) hw] at hh

end Kondo
