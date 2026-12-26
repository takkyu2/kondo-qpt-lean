module

public import Kondo.HeatWall

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

open Mirror Choi NormedSpace
open scoped Kronecker

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {J : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  (hw : Wall J η l r σ) (hp : bipartite J η)

def evolve (d : W → ℝ) (t : ℝ) (A B : Op W) :=
  NormedSpace.exp ((-t) • chain d A B)

theorem evolve_good {D : Type} [Fintype D] {t : ℝ} (ht : 0 ≤ t) {d : W → ℝ}
    (hd : ∀ i, 0 ≤ d i) (A : D → Op W) :
    Choi.Good (fun i j => evolve d t (A i) (A j)) := by
  have he (i j : D) : -(t) • chain d (A i) (A j) =
      t • coupling d + Choi.drift ((-t) • A i) ((-t) • A j) := by
    simp only [chain,Choi.drift,smul_sub,smul_kronecker,kronecker_smul,
      smul_add]
    simp only [neg_smul]
    abel
  simp only [evolve,he]
  exact drift_exp ((coupling_good hd).scale ht) (fun i => (-t) • A i)

theorem evolve_square {t : ℝ} (ht : 0 ≤ t) {d : W → ℝ}
    (hd : ∀ i, 0 ≤ d i) (A B : Op W) :
    (trace (evolve d t A B))^2 ≤ trace (evolve d t A A)*trace (evolve d t B B) :=
  (evolve_good ht hd (fun i : Bool => if i then A else B)).trace_sq true false

def partitionF (o : V → ℕ) (J : V → V → ℝ) (g u t : ℝ) (f k : V → ℝ) :=
  trace (heat (t • field o J g u f k) 1)

theorem partition_eq (o : V → ℕ) (J : V → V → ℝ) (g u t : ℝ) (f k : V → ℝ) :
    partitionF o J g u t f k = trace (exp ((-t) • field o J g u f k)) := by
  rw [partitionF,heat,div_one,smul_smul,neg_one_mul]

include hp in
theorem single_trace (hj : ∀ i j, J i j = J j i) (g u t : ℝ) (f k : V → ℝ) :
    partitionF (priority hw.sides) J g u t f k =
      trace (evolve (wallJ J η l r σ) t (siteH J l g u (f ∘ l,k ∘ l))
        (siteH J l g u (-(f ∘ r),-(k ∘ r)))) := by
  rw [partition_eq,← iso_trace (unfoldSpace hw hp),iso_exp,map_smul,chain_iso hw hp hj]
  rfl

include hp in
theorem square (hj : ∀ i j, J i j = J j i) (g u : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {f k a b p q : V → ℝ} (hf : copy l r f a b) (hk : copy l r k p q) :
    partitionF (priority hw.sides) J g u t f k ^ 2 ≤
      partitionF (priority hw.sides) J g u t a p * partitionF (priority hw.sides) J g u t b q := by
  simp only [single_trace hw hp hj,hf.1,hf.2.1,hf.2.2.1,hf.2.2.2,
    hk.1,hk.2.1,hk.2.2.1,hk.2.2.2]
  exact evolve_square ht hw.cut _ _

end Clifford

end Kondo
