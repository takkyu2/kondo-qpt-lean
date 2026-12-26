module

public import Kondo.Center

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

variable {e : ℝ} {X Y P N : Panels V} {s a b : Bits V}

theorem Cone.pane_eigen (C : Cone o J g u e X) (F : Floor o J η g u e)
    (p q : Bool) : H o J g u *ᵥ join o η (pane X p q) = e • join o η (pane X p q) := by
  rw [← F.action_zero,← pane_penalty,C.eig]
  rfl

theorem Cone.pane_pos (C : Cone o J g u e X) (p : Bool) (s : Bits V) :
    (pane X p p s).PosSemidef := (C.pos s).submatrix (fun a => (p,a))

theorem Splits.side_active {Z : ArrayM V} (h : Splits o J g u e Z P N)
    (hz : Z s a a ≠ 0) : ∃ p, P s (p,a) (p,a) ≠ 0 := by
  by_contra! hh
  have hl := h.left.diag_dead hh
  have hr : Dead N s a := by
    apply h.right.diag_dead
    intro p
    have he := congrArg (fun X : Panels V => X s (p,a) (p,a)) h.eq
    simpa [hh,symmetricCopy] using he
  exact hz (h.col ⟨hl,hr⟩ a)

def PositiveWave (o : V → ℕ) (η : V → ℝ) (v : Config V → ℝ) :=
  ∀ s, (wave o η v s).PosSemidef

theorem Floor.witness (F : Floor o J η g u e) (hv : H o J g u *ᵥ v = e • v)
    (hm : Mid o η v) (hp : pole o η v ≠ 0) :
    ∃ w : Config V → ℝ, H o J g u *ᵥ w = e • w ∧ Mid o η w ∧
      PositiveWave o η w ∧ pole o η w ≠ 0 := by
  obtain ⟨P,N,h⟩ := F.split hv
  obtain ⟨p,ht⟩ := h.side_active hp
  refine ⟨_,h.left.pane_eigen F p p,?_,?_,?_⟩
  · intro s a hx
    rw [wave_join F.bp.1]
    exact dead_iff.mp (h.dead F (hm s a hx)).1 p (p,a)
  · intro s
    rw [wave_join F.bp.1]
    exact h.left.pane_pos p s
  rw [pole,wave_join F.bp.1]
  exact ht

def opposite (s : Bits V) : Bits V := fun i => !(s i)

theorem atomic_zero (s a b : Bits V) (h : ¬(a = opposite s ∧ b = opposite s)) :
    vacuum V (unpack s a b) = 0 := by
  have h' : ∃ i, ¬(a i = !(s i) ∧ b i = !(s i)) := by
    by_contra! hh
    exact h ⟨funext (fun i => (hh i).1),funext (fun i => (hh i).2)⟩
  obtain ⟨i,hi⟩ := h'
  apply prod_eq_zero (mem_univ i)
  change localVac (basis (s i) (a i) (b i)) = 0
  revert hi
  cases s i <;> cases a i <;> cases b i <;> norm_num [localVac,basis]

theorem atomic_term (o : V → ℕ) (η : V → ℝ) (s : Bits V) :
    wave o η (vacuum V) s (opposite s) (opposite s) = ∏ i, η i := by
  rw [wave_entry,phase,strings,switches,switches,switches,vacuum,
    ← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  change _ * localVac (basis (s i) (!(s i)) (!(s i))) = _
  simp only [mul_assoc (offset _ _),before_sq,mul_one]
  have he : opposite s i = !(s i) := rfl
  rw [he]
  cases s i <;> norm_num [basis,localVac,mul_assoc,offset_sq]

theorem atomic_dot (o : V → ℕ) (hp : ∀ i, η i * η i = 1) (v : Config V → ℝ) :
    vacuum V ⬝ᵥ v = (∏ i, η i) * ∑ s, wave o η v s (opposite s) (opposite s) := by
  rw [← wave_pair hp o,pairM_entry,Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single (opposite s)]
  · rw [sum_eq_single (opposite s)]
    · rw [atomic_term]
    · intro b _ hb
      rw [wave_entry,atomic_zero _ _ _ (fun h => hb h.2),mul_zero,zero_mul]
    · simp
  · intro a _ ha
    exact sum_eq_zero fun b _ => by
      rw [wave_entry,atomic_zero _ _ _ (fun h => ha h.1),mul_zero,zero_mul]
  · simp

theorem PositiveWave.overlap (hp : ∀ i, η i * η i = 1) (hx : PositiveWave o η v)
    (hz : pole o η v ≠ 0) : vacuum V ⬝ᵥ v ≠ 0 := by
  rw [atomic_dot o hp]
  apply mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => left_ne_zero_of_mul_eq_one (hp i)))
  intro h
  have hn (s : Bits V) : 0 ≤ wave o η v s (opposite s) (opposite s) := (hx s).diag_nonneg
  exact hz ((sum_eq_zero_iff_of_nonneg (fun s _ => hn s)).mp h (down V) (mem_univ _))

theorem Floor.centered (F : Floor o J η g u e) (hc : ∀ i j, Reach J i j)
    (hv : H o J g u *ᵥ v = e • v) (hm : Mid o η v) (ho : vacuum V ⬝ᵥ v = 0) :
    v = 0 := by
  by_cases hp : pole o η v = 0
  · exact F.centered_unique hc hv hm hp
  obtain ⟨w,hw,hn,hx,hz⟩ := F.witness hv hm hp
  obtain ⟨r,rfl⟩ := F.centered_prop hc hw hn hv hm hz
  rw [dotProduct_smul,smul_eq_mul] at ho
  rw [(mul_eq_zero.mp ho).resolve_right (hx.overlap F.bp.1 hz),zero_smul]

end Fold
end Kondo
