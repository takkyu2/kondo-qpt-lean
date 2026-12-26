module

public import Kondo.RouteLabel

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

abbrev Entry := Point × ℕ

def images (e : Entry) : List Entry :=
  let a := e.1.1
  let b := e.1.2.1
  let c := e.1.2.2
  let v := e.2
  if a = b then
    if b = c then [e] else [e,((a,c,b),v),((c,a,b),v)]
  else if b = c then [e,((b,a,c),v),((b,c,a),v)]
  else [e,((a,c,b),v),((c,a,b),v),((b,a,c),v),((b,c,a),v),((c,b,a),v)]

def Sound (s : List Entry) : Prop := ∀ e ∈ s, Known e.1 e.2

theorem Sound.cons {p : Point} {v : ℕ} {s : List Entry} (he : Known p v)
    (hs : Sound s) : Sound ((p,v)::s) := by
  intro e ho
  rcases List.mem_cons.mp ho with rfl|h
  · exact he
  exact hs _ h

theorem empty_sound : Sound [] := by simp [Sound]

theorem images_sound {e : Entry} (he : Known e.1 e.2) : Sound (images e) := by
  obtain ⟨⟨a,b,c⟩,v⟩ := e
  change Known (a,b,c) v at he
  simp only [images]
  split
  · split
    · exact Sound.cons he empty_sound
    exact Sound.cons he (Sound.cons he.tail (Sound.cons (Known.swap (Known.tail he)) empty_sound))
  split
  · exact Sound.cons he (Sound.cons he.swap (Sound.cons (Known.tail (Known.swap he)) empty_sound))
  exact Sound.cons he (Sound.cons he.tail (Sound.cons (Known.swap (Known.tail he)) (Sound.cons he.swap
    (Sound.cons (Known.tail (Known.swap he)) (Sound.cons (Known.swap (Known.tail (Known.swap he))) empty_sound)))))

theorem Sound.flat {s : List Entry} (h : Sound s) : Sound (s.flatMap images) := by
  intro e he
  obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp he
  exact images_sound (h _ ha) e he

end Routes

end Kondo
