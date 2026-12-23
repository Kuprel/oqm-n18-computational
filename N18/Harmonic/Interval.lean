import N18.Harmonic.FiniteOffers
/-!
# A finite interface for proving an interval of Schmidt parameters

The left and right endpoints below are expressed in integer
millionths of the bias 2p − 1.
-/
noncomputable section
namespace N18.Harmonic

def Covers (a b : ℕ) := ∀ p : ℝ, 1/2 < p → p < 1 →
  prob a ≤ bias p → bias p ≤ prob b → OneBit p

variable {a b c δ : ℕ} {m : Bool} {g G : Grid} {q : Tiny.Curve} {l r : Law}
    {v w : String}

theorem Covers.join (h : Covers a b) (h' : Covers b c) : Covers a c := by
  intro p hp hq ha hc
  rcases le_total (bias p) (prob b) with hb|hb
  · exact h p hp hq ha hb
  · exact h' p hp hq hb hc

structure MeshPair (m : Bool) (g G : Grid) (q : Tiny.Curve) : Prop where
  small : Checked m g
  large : Checked m G
  reflectSmall : Angle.reflectOK g.lon = true
  reflectLarge : Angle.reflectOK G.lon = true
  curve : g.lon.all q.check = true

theorem mesh_pair (hs : layout g = true) (ht : layout G = true)
    (hc : g.lon.all q.check = true) (ha : angleCheck m g.lon = true)
    (hb : angleCheck m G.lon = true) : MeshPair m g G q :=
  ⟨layout_sound hs ha,layout_sound ht hb,reflect_checked ha,reflect_checked hb,hc⟩

structure AtVertex (m : Bool) (g G : Grid) (δ a : ℕ) (l : Law) (v : String) : Prop where
  verified : Vertex m g G (prob δ) l v
  param : l.c = a

theorem at_vertex {z : String} (mesh : MeshPair m g G q)
    (hl : Law.check m l = true) (hc : l.c = a) (he : equator g v = true)
    (hi : Packet.checkHigh l G δ z = true) (lo : Tiny.checkLow q l g δ v = true) :
    AtVertex m g G δ a l v := by
  refine ⟨⟨hl,he,?_,?_⟩,hc⟩
  · exact fun _ h => small_corner mesh.small mesh.reflectSmall mesh.curve h lo
  · exact fun _ h => large_corner mesh.large mesh.reflectLarge hl h hi

theorem MeshPair.covers (mesh : MeshPair m g G q) (hd : 0 < δ)
    (hl : AtVertex m g G δ a l v) (hr : AtVertex m g G δ b r w)
    (hb : biasPair l r = true) (hk : Shield.protect m l r g v w = true) : Covers a b := by
  intro p hp hq ha hc
  have hδ : 0 < prob δ := div_pos (Nat.cast_pos.mpr hd) m_pos
  have left : l.C ≤ bias p := by rw [Law.C,hl.param]; exact ha
  have right : bias p ≤ r.C := by rw [Law.C,hr.param]; exact hc
  obtain ⟨C⟩ := candidate_of hp hq mesh.small mesh.large hl.verified hr.verified
    hb hk hδ left right
  exact C.oneBit hp hq

theorem covers_range (h : Covers 140000 180000) {p : ℝ}
    (hp : 57/100 ≤ p) (hq : p ≤ 59/100) : OneBit p := by
  apply h p (by linarith) (by linarith)
  · norm_num [prob,bias]
    linarith only [hp]
  · norm_num [prob,bias]
    linarith only [hq]

#print axioms MeshPair.covers
#print axioms covers_range
end N18.Harmonic
