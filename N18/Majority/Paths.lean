import N18.Majority.Lane

/-! # Physical intervals covered by the two meshes -/
noncomputable section
namespace N18.Majority
open Harmonic (U u_pos coord coord_mono walk extended Dir)

def NorthLink (p q : North) := p.b.next q.b = true ∧ cohabit p q = true

structure TripleLink (b : Budget) (p q : Triple) : Prop where
  roll : p.roll = q.roll
  first : p.low.next q.low = true
  last : p.high.next q.high = true
  near : close b p.low q.low = true
  far : close b p.high q.high = true

theorem north_path {p : North} {ps : List North}
    (h : chainTest (fun u v : North => u.b.next v.b) (p::ps) = true)
    (k : adjacentN (p::ps) = true) (last : ((p::ps).getLastD default).b.z = 3*U) :
    Trail northY NorthLink p ps := by
  induction ps generalizing p with
  | nil =>
    have e : p.b.z = 3*U := last
    have := u_pos
    rw [Trail,northY,Band.Z,e,Nat.cast_mul,Nat.cast_ofNat,div_self (by positivity)]
  | cons q ps ih =>
    rw [chainTest,Bool.and_eq_true] at h
    rw [adjacentN,Bool.and_eq_true] at k
    have e := Band.next_le h.1
    rw [Trail]
    exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (by positivity),
      fun _ => ⟨h.1,k.1⟩,ih h.2 k.2 last⟩

theorem triple_path {b : Budget} {p : Triple} {ps : List Triple}
    (h : chainTest (neighboring b) (p::ps) = true)
    (last : ((p::ps).getLastD default).x = U) :
    Trail tripleY (TripleLink b) p ps := by
  induction ps generalizing p with
  | nil =>
    have e : p.x = U := last
    rw [Trail,tripleY,coord,e,div_self u_pos.ne']
  | cons q ps ih =>
    rw [chainTest,Bool.and_eq_true] at h
    obtain ⟨e,k⟩ := h
    simp only [neighboring,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at e
    rw [Trail]
    refine ⟨coord_mono.monotone e.1,fun hl => ?_,ih k last⟩
    rcases e.2 with a|⟨⟨⟨⟨a,c⟩,d⟩,f⟩,g⟩
    · exact False.elim ((ne_of_lt hl) (by simp only [tripleY,a]))
    exact ⟨a,c,d,f,g⟩

structure Routes (b : Budget) (g : Spec) : Prop where
  expense : b.check g = true
  weights : weightsOK g = true
  path : walk Dir.next (extended g.tilts) = true
  incl : (extended g.tilts).all inclination = true
  near : walk (tight b) (extended g.tilts) = true
  north : Covering northY NorthLink g.ns
  south : Covering tripleY (TripleLink b) g.ts
  goodN : ∀ p ∈ g.ns, northShape p = true
  goodF : ∀ p ∈ g.ts, tripleShape p = true

theorem routes_of_tests {b : Budget} {g : Spec} {vs : List Vertex}
    (h : geometry b g vs = true) (a : weightsOK g = true) : Routes b g := by
  simp only [geometry,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc,hd⟩,hi⟩,ht⟩,hn⟩,hx⟩,hm⟩,hy⟩,_⟩,_⟩ := h
  refine ⟨hc,a,hd,hi,ht,?_,?_,List.all_eq_true.mp hn,List.all_eq_true.mp hm⟩
  · simp only [weightsOK,Bool.and_eq_true,decide_eq_true_eq] at a
    obtain ⟨⟨⟨⟨⟨⟨h₀,h₁⟩,_⟩,_⟩,_⟩,_⟩,ha⟩ := a
    cases e : g.ns with
    | nil =>
      rw [e] at h₀ h₁
      have : (0:ℕ) = 3*U := h₀.symm.trans h₁
      norm_num [U] at this
    | cons p ps =>
      rw [e] at h₀ h₁ hx ha
      refine ⟨p,ps,rfl,?_,north_path hx ha h₁⟩
      change p.b.z = 0 at h₀
      simp [northY,Band.Z,h₀]
  · simp only [weightsOK,Bool.and_eq_true,decide_eq_true_eq] at a
    obtain ⟨⟨⟨⟨⟨_,h₀⟩,h₁⟩,_⟩,_⟩,_⟩ := a
    cases e : g.ts with
    | nil =>
      rw [e] at h₀ h₁
      have : (0:ℕ) = U := h₀.symm.trans h₁
      norm_num [U] at this
    | cons p ps =>
      rw [e] at h₀ h₁ hy
      refine ⟨p,ps,rfl,?_,triple_path hy h₁⟩
      change p.x = 0 at h₀
      simp [tripleY,coord,h₀]

#print axioms routes_of_tests
end N18.Majority
