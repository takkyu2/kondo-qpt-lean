module

public import Kondo.BitRead
public import Kondo.BitOrder
public import Kondo.BitCost

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold Clifford Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {J : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  (hw : Wall J η l r σ) (hp : bipartite J η)

def overlays (v : Bool → W → ℝ) (d k : W → ℝ) (a b : Bool) :=
  fun i => v a i + orient (k i) a b * d i

include hp in
theorem scan_cover (hj : ∀ i j, J i j = J j i) (g u : ℝ)
    {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : n ≠ 0)
    (v : Bool → W → ℝ) (k : W → ℝ) (a b : Bool) (w : V → ℝ)
    (hl : w ∘ l = overlays v (wallJ J η l r σ) k a b)
    (hr : -(w ∘ r) = overlays v (wallJ J η l r σ) k b a) :
    scan J η l r σ g u t n
      (covers (bid t k) (rates t (amplitude (wallJ J η l r σ))) (payload v)) a b =
    trStep (priority hw.sides) J g u t n w := by
  apply scan_eq hw hp hj _ _ _ hn
  · rw [hl]
    exact cover_formula ht _ hw.cut _ _ _ _
  · rw [hr]
    exact cover_formula ht _ hw.cut _ _ _ _

include hw hp in
theorem reflect_step {o : V → ℕ} (ho : Function.Injective o)
    (hj : ∀ i j, J i j = J j i) (g u : ℝ) {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hn : n ≠ 0) (k : W → ℝ) (f a b : V → ℝ)
    (hl : ∀ i, f (l i) = a (l i) + k i * wallJ J η l r σ i)
    (hr : ∀ i, f (r i) = b (r i) + k i * wallJ J η l r σ i)
    (ha : ∀ i, a (r i) = -a (l i)) (hb : ∀ i, b (l i) = -b (r i)) :
    let Z := trStep o J g u t n
    (Z f)^2 ≤ Real.exp (n * (4 * t^2 * ∑ i, (k i)^2)) * (Z a * Z b) := by
  let v := fun c : Bool => if c then -(b ∘ r) else a ∘ l
  have he := score_bound (amplitude (wallJ J η l r σ))
    (halfH J l g u) (leg (ordering W)) (bid t k) (payload v) ht n
  have hm := scan_cover hw hp hj g u ht hn v k false true f
    (by funext i; simp [overlays,v,orient,hl]) (by funext i; simp [overlays,v,orient,hr,add_comm])
  have h1 := scan_cover hw hp hj g u ht hn v k false false a
    (by funext i; simp [overlays,v,orient]) (by funext i; simp [overlays,v,orient,ha])
  have h2 := scan_cover hw hp hj g u ht hn v k true true b
    (by funext i; simp [overlays,v,orient,hb]) (by funext i; simp [overlays,v,orient])
  dsimp only
  rw [tr_order ho (priority_inj hw.sides) _ _ _ _ f hn,
    tr_order ho (priority_inj hw.sides) _ _ _ _ a hn,
    tr_order ho (priority_inj hw.sides) _ _ _ _ b hn,← hm,← h1,← h2,← bid_cost]
  exact he

end Pulse

end Kondo
