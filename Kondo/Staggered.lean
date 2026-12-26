module

public import Kondo.StrictGram
public import Kondo.SpinTail

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

variable {e : ℝ} {X Y P N : Panels V} {s a b : Bits V}

theorem raise_z : comm plus locZ = -raiseS := by
  rw [z_diag]
  simp +decide [comm,plus,raising,raiseS,mul_add,add_mul,mul_sub,sub_mul,E_mul]
  module

theorem raise_el : comm plus elZ = -raiseC := by
  have he := axis_plus
  rw [comm_swap,axial] at he
  have hh : comm plus (locZ+elZ) = comm plus locZ + comm plus elZ := by
    simp only [comm,mul_add,add_mul]; abel
  rw [hh,raise_z] at he
  have ht : comm plus elZ = -plus + raiseS := by
    conv => rhs; rw [← he]
    abel
  rw [ht,plus]
  abel

theorem el_plus : comm plus raiseCᵀ = (2:ℝ) • elZ := by
  have he := axial_eq
  have ht : comm plus plusᵀ = comm plus raiseSᵀ + comm plus raiseCᵀ := by
    simp only [plus,transpose_add,comm,add_mul,mul_add]; abel
  rw [ht,z_plus,axial,smul_add] at he
  exact add_left_cancel he

theorem singlet_identity (hz : SpinZero v) (A X B Y : Atom)
    (ha : comm plus A = -X) (hb : comm plus Yᵀ = (2:ℝ) • B) (i j : V) :
    v ⬝ᵥ (atSite i X * atSite j Yᵀ) *ᵥ v =
      2*(v ⬝ᵥ (atSite i A * atSite j B) *ᵥ v) := by
  let R := atSite i A * atSite j Yᵀ
  have he : v ⬝ᵥ comm (total V plus) R *ᵥ v = 0 := by
    simp only [comm,sub_mulVec,← mulVec_mulVec,hz.1,mulVec_zero,sub_zero]
    rw [dotProduct_mulVec,← mulVec_transpose,hz.2.1,zero_dotProduct]
  unfold R at he
  rw [comm_right,total_local,total_local,ha,hb,lift_neg,lift_smul,neg_mul,mul_smul_comm,
    add_mulVec,neg_mulVec,smul_mulVec,dotProduct_add,dotProduct_neg,dotProduct_smul,
    smul_eq_mul] at he
  linarith

def lowerL (η : V → ℝ) (i : V) (v : Config V → ℝ) :=
  (-η i) • (atSite i raiseSᵀ *ᵥ v)

def lowerE (η : V → ℝ) (i : V) (v : Config V → ℝ) :=
  η i • (atSite i raiseCᵀ *ᵥ v)

def raiseE (η : V → ℝ) (i : V) (v : Config V → ℝ) :=
  η i • (atSite i raiseC *ᵥ v)

theorem adj_spin (X : Atom) (i : V) (v w : Config V → ℝ) :
    (atSite i Xᵀ *ᵥ v) ⬝ᵥ w = v ⬝ᵥ atSite i X *ᵥ w := by
  rw [dotProduct_mulVec,← mulVec_transpose,lift_transpose]

theorem lowerL_wave (hp : ∀ i, η i * η i = 1) (o : V → ℕ)
    (i : V) (v : Config V → ℝ) (s : Bits V) :
    wave o η (lowerL η i v) s = if s i then 0 else wave o η v (flip i s) := by
  rw [lowerL,map_smul,Pi.smul_apply,wave_lower hp]
  split <;> simp [smul_smul,hp]

theorem lowerE_wave (ho : Function.Injective o) (hp : ∀ i, η i * η i = 1)
    (i : V) (v : Config V → ℝ) (s : Bits V) :
    wave o η (lowerE η i v) s =
      mode o i false * wave o η v s * (mode o i false)ᵀ := by
  rw [lowerE,map_smul,Pi.smul_apply,exchange_down hp ho,smul_smul,hp,one_smul,
    mode_trans,Bool.not_false]

theorem raiseE_wave (ho : Function.Injective o) (hp : ∀ i, η i * η i = 1)
    (i : V) (v : Config V → ℝ) (s : Bits V) :
    wave o η (raiseE η i v) s =
      mode o i true * wave o η v s * (mode o i true)ᵀ := by
  rw [raiseE,map_smul,Pi.smul_apply,exchange_up hp ho,smul_smul,hp,one_smul,
    mode_trans,Bool.not_true]

theorem PositiveWave.lowL (hw : PositiveWave o η v) (hp : ∀ i, η i * η i = 1) (i : V) :
    PositiveWave o η (lowerL η i v) := by
  intro s
  rw [lowerL_wave hp]
  split
  · exact PosSemidef.zero
  · exact hw _

theorem PositiveWave.lowE (hw : PositiveWave o η v) (ho : Function.Injective o)
    (hp : ∀ i, η i * η i = 1) (i : V) : PositiveWave o η (lowerE η i v) := by
  intro s
  rw [lowerE_wave ho hp]
  exact transport_pos (hw _) _

theorem PositiveWave.highE (hw : PositiveWave o η v) (ho : Function.Injective o)
    (hp : ∀ i, η i * η i = 1) (i : V) : PositiveWave o η (raiseE η i v) := by
  intro s
  rw [raiseE_wave ho hp]
  exact transport_pos (hw _) _

theorem PositiveWave.pair {w : Config V → ℝ} (hv : PositiveWave o η v)
    (hw : PositiveWave o η w) (hp : ∀ i, η i * η i = 1) (s : Bits V)
    (hs : 0 < trace (wave o η v s * wave o η w s)) :
    0 < v ⬝ᵥ w := by
  rw [← wave_pair hp o,pairM]
  simp_rw [real_pos_trans (hv _)]
  exact sum_pos' (fun t _ => pos_product (hv t) (hw t)) ⟨s,mem_univ s,hs⟩

end Fold
end Kondo
