module

public import Kondo.NoisePick
public import Kondo.WickSublist
public import Kondo.WickSystem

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

/-- Replace each leg i by a_i times the physical field plus an independent
Gaussian noise of covariance K. Only the total covariance is kept fixed
during the interpolation. -/
def mix (p : J → I) (a : J → ℝ) (K : J → J → ℝ) :
    List J → (List I → ℝ) → ℝ :=
  (measure (fun w : List J => w.length)).wf.fix (C := fun _ => (List I → ℝ) → ℝ)
    (fun A k G => match A with
      | [] => G []
      | i::W => a i * k W (Nat.lt_succ_self W.length) (fun u => G (p i::u)) +
          cut K i W (fun w => if h : w.length < (i::W).length then k w h G else 0))

@[simp] theorem mix_nil (p : J → I) (a : J → ℝ) (K : J → J → ℝ) (G : List I → ℝ) :
    mix p a K [] G = G [] := by rw [mix,WellFounded.fix_eq]

theorem mix_cons (p : J → I) (a : J → ℝ) (K : J → J → ℝ) (i : J) (W : List J)
    (G : List I → ℝ) :
    mix p a K (i::W) G = a i * mix p a K W (fun u => G (p i::u)) +
      cut K i W (fun w => mix p a K w G) := by
  rw [mix,WellFounded.fix_eq]
  refine congrArg (_ + ·) (cut_congr fun w hw => ?_)
  exact dite_eq_left (by simp; omega)

theorem mix_sub (p : J → I) (a : J → ℝ) (K : J → J → ℝ) (W : List J)
    (G H : List I → ℝ) :
    mix p a K W (fun w => G w-H w) = mix p a K W G-mix p a K W H := by
  induction W using (measure (fun w : List J => w.length)).wf.induction generalizing G H with
  | _ W ih =>
    cases W with
    | nil => simp
    | cons i W =>
      simp only [mix_cons]
      rw [ih W (Nat.lt_succ_self W.length) (fun w => G (p i::w)) (fun w => H (p i::w))]
      rw [cut_congr (g := fun w => mix p a K w G-mix p a K w H)
        (fun w hw => ih w (show w.length < (i::W).length by simp; omega) G H),cut_sub]
      ring

theorem mix_mul (p : J → I) (a : J → ℝ) (K : J → J → ℝ) (W : List J)
    (c : ℝ) (G : List I → ℝ) :
    mix p a K W (fun w => c*G w) = c*mix p a K W G := by
  induction W using (measure (fun w : List J => w.length)).wf.induction generalizing G with
  | _ W ih =>
    cases W with
    | nil => simp
    | cons i W =>
      simp only [mix_cons]
      rw [ih W (Nat.lt_succ_self W.length) (fun w => G (p i::w))]
      rw [cut_congr (g := fun w => c • mix p a K w G)
        (fun w hw => ih w (show w.length < (i::W).length by simp; omega) G),cut_factor]
      rw [smul_eq_mul]
      ring

def read (p : J → I) (a : J → ℝ) (K : J → J → ℝ) (W : List J) : (List I → ℝ) →ₗ[ℝ] ℝ where
  toFun := mix p a K W
  map_add' G H := by
    have h := mix_sub p a K W (G+H) H
    change mix p a K W (G+H-H) = _ at h
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  map_smul' c G := mix_mul p a K W c G

theorem read_apply (p : J → I) (a : J → ℝ) (K : J → J → ℝ) (W : List J)
    (G : List I → ℝ) : read p a K W G = mix p a K W G := rfl

end Noise

end Kondo
