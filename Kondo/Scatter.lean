module

public import Kondo.GramTrip
public import Kondo.Mixed

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I : Pattern V}
  {A B : Op V} {Y Z : Atom} {η : V → ℝ}


/-- Normalized sector weights for one independent, rotationally invariant leg. -/
structure Fractions (i j : V) (A : Op V) (l r n : ℝ) : Prop where
  full : vacNorm A = n
  left : quad A (P i) = l * n^2
  right : quad A (P j) = r * n^2
  both : quad A (P i * P j) = l * r * n^2

theorem Fractions.swap {l r n : ℝ} (h : i ≠ j) (hf : Fractions i j A l r n) :
    Fractions j i A r l n where
  full := hf.full
  left := hf.right
  right := hf.left
  both := by rw [P_comm h.symm,mul_comm r l,hf.both]

theorem LegInput.ratios {a : ℝ} (ho : Function.Injective o) (h : i ≠ j)
    (ha : LegInput i j A a) (B : Op V) (hq : Q j * B = B) :
    Fractions i j (bond o i j * (A * B)) a (1/4) (vacNorm (A * B)) := by
  have he : quad B (Aᵀ * A * Q j) = vacNorm (A * B)^2 := by
    rw [← quad_sq B A]
    apply quad_eq
    rw [mul_assoc _ (Q j),hq]
  constructor
  · apply (sq_eq_sq₀ (vnorm_nn _) (vnorm_nn _)).mp
    rw [← quad_sq,bond_trans,quad_sandwich B,ha.full ho h,quad_sq]
  · rw [quad_sandwich,bond_trans,quad_sandwich,ha.left ho h,map_smul,smul_eq_mul,quad_sq]
  · rw [quad_sandwich,bond_trans,quad_sandwich,ha.right ho h,map_smul,smul_eq_mul,he]
  · rw [quad_sandwich,bond_trans,quad_sandwich,ha.both ho h,map_smul,smul_eq_mul,he]
    ring

theorem LegInput.iso {a : ℝ} (ho : Function.Injective o) (h : i ≠ j)
    (ha : LegInput i j A a) (B : Op V) :
    vacNorm (bond o i j * (A * B)) = vacNorm (A * B) := by
  apply (sq_eq_sq₀ (vnorm_nn _) (vnorm_nn _)).mp
  rw [← quad_sq,bond_trans,quad_sandwich B,ha.full ho h,quad_sq]

theorem LegInput.single {a : ℝ} (ho : Function.Injective o) (h : i ≠ j)
    (ha : LegInput i j A a) (B : Op V) :
    quad (bond o i j * (A * B)) (P i) = a * vacNorm (A * B)^2 := by
  rw [quad_sandwich,bond_trans,quad_sandwich,ha.left ho h,map_smul,smul_eq_mul,quad_sq]

/-- The charged-pair input has two nonnegative squared amplitudes, with
total equal to the weight of its eta-singlet component. -/
structure ChannelsQQ (i j : V) (A : Op V) (n : ℝ) : Prop where
  full : vacNorm A ^ 2 = 4 * n^2
  left : quad A (P i) = n^2
  right : quad A (P j) = n^2

theorem QQ_channels (ho : Function.Injective o) (h : i ≠ j)
    (hq : Q i * Q j * A = A) :
    ChannelsQQ i j (bond o i j * A) (vacNorm (etaProj i j * A)) := by
  have hh : occ i * occ j * (bond o i j * A) = bond o i j * A := by
    rw [← mul_assoc,bond_SS ho h,mul_assoc,hq]
  have he : quad A (etaProj i j) = vacNorm (etaProj i j * A)^2 :=
    quad_proj _ (eta_trans h) (eta_sq h)
  have hl : P i * (occ i * occ j) = P i * occ j := by rw [← mul_assoc,P_occ]
  have hr : P j * (occ i * occ j) = occ i * P j := by
    rw [← mul_assoc,P_occ_comm h.symm,mul_assoc,P_occ]
  constructor
  · rw [← quad_sq,bond_trans]
    have hq' : quad A (bond o i j * bond o i j) =
        quad A (bond o i j * bond o i j * (Q i * Q j)) :=
      quad_eq (by rw [mul_assoc _ (Q i * Q j),hq])
    rw [hq',bond_pair ho h,map_smul,smul_eq_mul,he]
  · rw [quad_eq (A := bond o i j * A) (X := P i) (Y := P i * occ j) (by rw [← hl,mul_assoc,hh]),
      quad_sandwich,bond_trans,PS_image ho h,he]
  · rw [quad_eq (A := bond o i j * A) (X := P j) (Y := occ i * P j) (by rw [← hr,mul_assoc,hh]),
      quad_sandwich,bond_trans,SP_image ho h,he]

theorem QQ_fraction (ho : Function.Injective o) (h : i ≠ j)
    (hq : Q i * Q j * A = A) :
    vacNorm (etaProj i j * A) ≤ vacNorm A ∧
      2 * vacNorm (etaProj i j * A)^2 = quad A (etaCap i j) ∧
      vacNorm (bond o i j * A)^2 = 4 * vacNorm (etaProj i j * A)^2 := by
  have he := quad_proj A (eta_trans h) (eta_sq h)
  refine ⟨le_of_sq_le_sq ?_ (vnorm_nn _),?_,(QQ_channels ho h hq).full⟩
  · rw [← he]
    exact (quad_bounds _ (eta_trans h) (eta_sq h)).2
  · rw [← he,etaProj,map_smul,smul_eq_mul]
    ring

end Kondo
