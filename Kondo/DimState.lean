module

public import Kondo.DimPair

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Dimer

open Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V} {a b : ℝ}
  (h : Function.Bijective (Sum.elim l r))

variable {D A B : Atom}

def site (l r : W → V) (s : Bool) (k : W) := if s then r k else l k
def side (s : Bool) : ℝ := if s then -1 else 1

theorem map_site (s : Bool) (k : W) (D : Atom) (hA : skew A) :
    mirrorMap h (atSite (site l r s k) A *ᵥ vector h D) =
      side s • unitCell D k (arm D s A) := by
  cases s
  · simp [site,side,vector,m_left,local_tensor,unitCell,arm]
  simp [site,side,vector,m_right h _ hA,tensor_local,unitCell,arm]

theorem product (hD : pair D D = 1) (s t : Bool) (i j : W)
    (ha : skew A) (hb : skew B) :
    expect (vector h D) (atSite (site l r s i) Aᵀ * atSite (site l r t j) B) =
    side s * side t * pair (unitCell D i (arm D s A)) (unitCell D j (arm D t B)) := by
  rw [expect_apply,norm_vector h hD,div_one,← lift_transpose,← mulVec_mulVec,
    dotProduct_mulVec,vecMul_transpose,← maps_pair h,map_site h s i D ha,map_site h t j D hb]
  simp only [pair,transpose_smul,smul_mul_assoc,mul_smul_comm,trace_smul,smul_eq_mul]
  ring

def bondValue (D : Atom) (s t : Bool) (i j : W) (A : Atom) :=
  pair (unitCell D i (arm D s A)) (unitCell D j (arm D t A))

theorem vector_pair (hD : pair D D = 1) (s t : Bool) (i j : W) :
    expect (vector h D) (spinPair (site l r s i) (site l r t j)) =
    side s * side t * (bondValue D s t i j locZ +
      (bondValue D s t i j raiseSᵀ + bondValue D s t i j raiseS)/2) := by
  have hz := product h hD s t i j skew_z skew_z
  have hp := product h hD s t i j skew_lower skew_lower
  rw [z_trans] at hz
  rw [transpose_transpose] at hp
  rw [spinPair,map_add,map_smul,map_add,hz,hp,product h hD s t i j skew_raise skew_raise,
    smul_eq_mul,Nat.cast_ofNat]
  unfold bondValue
  ring

end Dimer

end Kondo
