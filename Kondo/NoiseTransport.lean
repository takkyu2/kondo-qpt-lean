module

public import Kondo.NoiseMix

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

theorem mix_map (v : J → D) (p' : D → I) (a' : D → ℝ) (K' : D → D → ℝ)
    (W : List J) (G : List I → ℝ) (hp : ∀ i, p' (v i) = p i) (ha : ∀ i, a' (v i) = a i)
    (hk : ∀ i j, K' (v i) (v j) = K i j) :
    mix p' a' K' (W.map v) G = mix p a K W G := by
  induction W using (measure (fun w : List J => w.length)).wf.induction generalizing G with
  | _ W ih =>
    cases W with
    | nil => simp
    | cons i W =>
      rw [List.map_cons,mix_cons,mix_cons,hp,ha,ih W (Nat.lt_succ_self _),
        cut_map K' i v W _ (hk i)]
      exact congrArg (_ + ·) (cut_congr fun w hw =>
        ih w (show w.length < (i::W).length by simp;omega) G)

theorem mix_pure (p : J → I) (K : J → J → ℝ) (W : List J) (G : List I → ℝ) :
    mix p (fun _ => 0) K W G = G [] * pf K W := by
  induction W using (measure (fun w : List J => w.length)).wf.induction with
  | _ W ih =>
    cases W with
    | nil => simp
    | cons i W =>
      rw [mix_cons,zero_mul,zero_add,pf_cons,cut_congr (g := fun w => G [] • pf K w)
        (fun w hw => ih w (show w.length < (i::W).length by simp;omega)),cut_factor]
      rfl

theorem no_cut {x : J} (f : List J → ℝ) (h : ∀ y ∈ W, K x y = 0) :
    cut K x W f = 0 := by
  induction W generalizing f with
  | nil => rfl
  | cons i w ih =>
    simp only [List.forall_mem_cons] at h
    rw [cut_cons,h.1,zero_smul,ih _ h.2,sub_zero]

theorem mix_actual (G : List I → ℝ) (W : List I) :
    mix id (fun _ => 1) (fun _ _ => 0) W G = G W := by
  induction W generalizing G with
  | nil => simp
  | cons i W ih => rw [mix_cons,one_mul,ih,no_cut _ (fun _ _ => rfl),add_zero]; rfl

end Noise

end Kondo
