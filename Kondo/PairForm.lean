module

public import Kondo.Transfer

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pairing

open Plane

variable {L : ℕ} {g u a k ε : ℝ} {d : Axis}
  {I D V : Type} [Fintype I] [Fintype D] [Fintype V] {p : I → V} {q : D → V}

variable {W : Site → Site → ℝ} {Y : ℕ → Site → Site → ℝ}

theorem form (hf : ∀ n, SpinForm (Y n))
    (hl : ∀ i j, Tendsto (fun n => Y n i j) atTop (𝓝 (W i j))) : SpinForm W := by
  refine ⟨fun i => tendsto_nhds_unique (hl i i)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((hf n).1 _).symm)),?_,?_,?_⟩
  · intro i j
    exact tendsto_nhds_unique (hl i j) ((hl j i).congr' (Eventually.of_forall
      fun n => (hf n).2.1 _ _))
  · intro i j
    exact le_of_tendsto ((hl i j).abs) (Eventually.of_forall fun n => (hf n).2.2.1 _ _)
  intro I _ p f
  have ht := tendsto_finsetSum (univ : Finset I) fun i _ =>
    tendsto_finsetSum (univ : Finset I) fun j _ => (hl (p i) (p j)).const_mul (f i * f j)
  exact ge_of_tendsto ht (Eventually.of_forall fun n => (hf n).2.2.2 I p f)

theorem periodic (hf : ∀ n, Periodic (Y n))
    (hl : ∀ i j, Tendsto (fun n => Y n i j) atTop (𝓝 (W i j))) : Periodic W :=
  fun x i j => tendsto_nhds_unique ((hl (honeyShift x i) (honeyShift x j)).congr'
    (Eventually.of_forall fun n => hf n x i j)) (hl i j)

theorem test {f : Pt → ℝ} {b : ℕ → Pt → ℝ} (h : ∀ n, Test (b n) k)
    (hl : ∀ x, Tendsto (fun n => b n x) atTop (𝓝 (f x))) : Test f k := by
  intro x s t α β
  have ht := tendsto_finsetSum s fun i _ => tendsto_finsetSum t fun j _ =>
    (hl (x+i-j)).const_mul (α i*β j)
  exact le_of_tendsto (ht.pow 2) (Eventually.of_forall fun n => h n x s t α β)

theorem closed_edges {B : Plane.Table} {Z : ℕ → Plane.Table}
    (h : ∀ n, Edges (Z n) k)
    (hl : ∀ s t x, Tendsto (fun n => Z n s t x) atTop (𝓝 (B s t x))) : Edges B k :=
  ⟨(h 0).1,fun t => ⟨test (fun n => ((h n).2 t).1)
    (fun x => (hl false t x).sub (hl true t x)),fun r => test (fun n => ((h n).2 t).2 r)
      (fun x => (hl false t (x+unitStep r)).sub (hl true t x))⟩⟩

end Pairing

end Kondo
