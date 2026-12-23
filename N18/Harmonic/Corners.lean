import N18.Harmonic.Reflection

/-!
# Bringing each certificate to the two ends of a tilt segment
-/
noncomputable section
namespace N18.Harmonic

theorem extended_mem {t : List Tilt} {d : Dir} (h : d ∈ extended t) :
    (d.pt,d.idx) ∈ t.zipIdx := by
  let a (z : Tilt × ℕ) : Dir := ⟨z.1,z.2,false,false⟩
  have ok (p : Dir) (hp : p ∈ t.zipIdx.map a) : (p.pt,p.idx) ∈ t.zipIdx := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    exact hz
  unfold extended at h
  change d ∈ (match t.zipIdx.map a with
    | [] => []
    | p :: ps => {p with negT := true} :: (p :: ps) ++ [{(p::ps).getLast! with negH := true}]) at h
  split at h
  · simp at h
  rename_i p ps e
  rw [e] at ok
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  have h₁ := ok p (by simp)
  have h₂ : (p::ps).getLast! ∈ p::ps := by
    rw [List.getLast!_eq_getLast?_getD,List.getLast?_eq_getLast_of_ne_nil (by simp)]
    exact List.getLast_mem (by simp)
  rcases h with ((rfl|rfl|h)|rfl)
  · exact h₁
  · exact h₁
  · exact ok _ (List.mem_cons_of_mem _ h)
  · exact ok (p::ps).getLast! h₂

variable {m : Bool} {g : Grid} {l : Law} {δ : ℕ} {d : Dir} {v : String}

/-- The large-cut inequality written using moments of the complement. -/
def coversLarge (g : Grid) (l : Law) (δ : ℝ) (d : Dir) :=
  ∀ x y, Good g x → Good g y → pairing rho (moment g x) ≤ 1-δ →
    payment g (Due false l d) x + payment g (Due true l d) y ≤
      Pair.outside (l.full false) base base (moment g x) (moment g x) +
      Pair.outside (l.full true) base base (moment g x) (moment g y)

theorem large_corner (hg : Checked m g) (hr : Angle.reflectOK g.lon = true)
    (hl : Law.check m l = true) (hd : d ∈ extended g.tilt)
    (h : Packet.checkHigh l g δ v = true) : coversLarge g l (prob δ) d := by
  unfold Packet.checkHigh at h
  have e := List.all_eq_true.mp h _ (extended_mem hd)
  have step := high_sound (Packet.readHeights v.toUTF8 d.idx) (hg.safe hl hd)
    (fun _ hp => (Lat.normal_of (hg.atoms _ hp)).1) (by rw [hg.weights];exact base_unit) (δ:=δ) e
  intro x y hx hy hb
  have hv (w : Fractions) : moment g (d.pull w) = fun i => moment g w (d.pivot i) :=
    funext (d.moment hg hr w)
  have hδ : pairing rho (moment g (d.pull x)) ≤ 1-prob δ := by
    rw [hv]
    exact (d.pair rho (moment g x)).le.trans hb
  have hh := step _ _ (d.pull_good hr hx) (d.pull_good hr hy) hδ
  rwa [d.ask hg hr,d.ask hg hr,hg.weights,hv,hv,d.outside_eq,d.outside_eq] at hh

theorem turn_dot (d : Dir) (w : Vec) (p : Lat) {r : Ray} (h : r.Valid) :
    pairing (fun i => w (d.pivot i)) (feature p r) = pairing w (feature p (d.turn r)) := by
  unfold pairing
  conv_rhs => rw [← d.sum]
  simp only [d.feature h,d.self]

theorem invoice_turn (hg : Checked m g) (hr : Angle.reflectOK g.lon = true)
    (d : Dir) (i : Ix) (s : Bool) (b : ByteArray) :
    expect g (score 1 (bid l (prob δ) (mark (Shield.prices b d)) i s) (Due s l d)) =
    invoice g l d.pt s (bid l (prob δ) (mark (Tiny.readOffer b d.idx)) (d.pivot i) s) := by
  unfold invoice
  rw [← d.average hr (fun p r => bill (beam l d.pt p) s
    (bid l (prob δ) (mark (Tiny.readOffer b d.idx)) (d.pivot i) s) p r)]
  refine expect_congr fun p _ r h => ?_
  rw [score,Due,one_mul,Dir.pull,bill,d.X (hg.rays _ h)]
  refine congrArg (max _) ?_
  have hh := funext (d.bid b l (prob δ) i s)
  rw [hh]
  exact turn_dot d _ _ (hg.rays _ h)

def coversSmall (g : Grid) (l : Law) (δ : ℝ) (d : Dir) (b : Vec) :=
  ∀ i, 0 < reserve i →
    expect g (score 1 (bid l δ b i false) (Due false l d)) +
    expect g (score 1 (bid l δ b i true) (Due true l d)) ≤ 1 + (δ/rho i)*b i

theorem small_corner {q : Tiny.Curve} (hg : Checked m g) (hr : Angle.reflectOK g.lon = true)
    (hc : g.lon.all q.check = true) (hd : d ∈ extended g.tilt)
    (h : Tiny.checkLow q l g δ v = true) :
    coversSmall g l (prob δ) d (mark (Shield.prices v.toUTF8 d)) := by
  unfold Tiny.checkLow at h
  have e := List.all_eq_true.mp h _ (extended_mem hd)
  have step := low_sound (q:=q) (l:=l) (g:=g) (δ:=δ) (t:=d.pt)
    (w:=Tiny.readOffer v.toUTF8 d.idx) hg.size.1 (List.all_eq_true.mp hc) e
  intro i hi
  rw [invoice_turn hg hr,invoice_turn hg hr,d.mark]
  exact step (d.pivot i) hi

#print axioms large_corner
#print axioms small_corner
end N18.Harmonic
