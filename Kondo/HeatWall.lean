module

public import Kondo.KronHeat
public import Kondo.ForceWall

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

def coupling (d : W → ℝ) : Duo (Config W) :=
  ∑ i, ∑ s : Bool, d i •
    ((line i s)ᵀ ⊗ₖ (line i s)ᵀ + line i s ⊗ₖ line i s)

theorem coupling_good {D : Type} {d : W → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Choi.Good (fun _ _ : D => coupling d) := by
  unfold coupling
  apply Choi.Good.sum (A := fun i (_ _ : D) => ∑ s : Bool, d i •
    ((line i s)ᵀ ⊗ₖ (line i s)ᵀ + line i s ⊗ₖ line i s))
  intro i
  apply Choi.Good.sum (A := fun s (_ _ : D) => d i •
    ((line i s)ᵀ ⊗ₖ (line i s)ᵀ + line i s ⊗ₖ line i s))
  intro s
  exact ((Choi.single (fun _ : D => (line i s)ᵀ)).add
    (Choi.single (fun _ : D => line i s))).scale (hd i)

theorem coupling_move (d : W → ℝ) (X : Op W) :
    coupling d *ᵥ flatten _ X = flatten _ (jump d X) := by
  simp only [coupling,Matrix.sum_mulVec,smul_mulVec,add_mulVec,action,transpose_transpose,
    jump,exchangeEdge,map_sum,map_smul,map_add]

def chain (d : W → ℝ) (A B : Op W) := Choi.drift A B - coupling d

theorem chain_move (d : W → ℝ) (A B X : Op W) :
    chain d A B *ᵥ flatten _ X = flatten _ (act d A B X) := by
  rw [act,map_sub,chain,sub_mulVec,drift_action,coupling_move]

def unfoldSpace := (reshape hw hp).trans (flatten (Config W))

def siteH (J : V → V → ℝ) (l : W → V) (g u : ℝ) (a : (W → ℝ) × (W → ℝ)) :=
  field (ordering W) (partJ J l) g u a.1 a.2

theorem chain_iso (hj : ∀ i j, J i j = J j i) (g u : ℝ) (f k : V → ℝ) :
    iso (unfoldSpace hw hp) (field (priority hw.sides) J g u f k) =
      chain (wallJ J η l r σ) (siteH J l g u (f ∘ l,k ∘ l))
        (siteH J l g u (-(f ∘ r),-(k ∘ r))) := by
  apply Choi.conjugate_eq
  intro x
  rw [chain_move,field_eq hw hp hj]
  rfl

end Clifford

end Kondo
