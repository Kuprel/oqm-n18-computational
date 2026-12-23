import N18.Harmonic.Tiny
import N18.Harmonic.Features

/-!
# Stored power sums on a tree
-/
noncomputable section
namespace N18.Harmonic.Tiny

def Tree.rays : Tree → List Ray
  | .leaf r => [r]
  | .node _ l r => l.rays ++ r.rays

def Tree.Valid : Tree → Prop
  | .leaf _ => True
  | .node s l r => s = l.stats.plus r.stats ∧ l.Valid ∧ r.Valid

theorem link_ok {l r : Tree} (hl : l.Valid) (hr : r.Valid) : (link l r).Valid :=
  ⟨rfl,hl,hr⟩

theorem link_rays (l r : Tree) : (link l r).rays = l.rays ++ r.rays := rfl

theorem chain (rs : List Ray) (x : Tree) (hx : x.Valid) :
    let t := rs.foldl (fun u r => link u (.leaf r)) x
    t.Valid ∧ t.rays = x.rays ++ rs := by
  induction rs generalizing x with
  | nil => simp [hx]
  | cons r rs ih =>
    obtain ⟨h₁,h₂⟩ := ih (link x (.leaf r)) (link_ok hx trivial)
    refine ⟨h₁,?_⟩
    simp only [List.foldl_cons,h₂,link_rays,Tree.rays,List.append_assoc,List.singleton_append]

theorem grow_ok (n : ℕ) (a : Ray) (rs : List Ray) :
    (grow n a rs).Valid ∧ (grow n a rs).rays = a::rs := by
  induction n generalizing a rs with
  | zero =>
    rw [grow]
    exact chain rs (.leaf a) trivial
  | succ n ih =>
    cases rs with
    | nil => simp [grow,Tree.Valid,Tree.rays]
    | cons b rs =>
      rw [grow]
      split
      · rw [grow]
        exact chain (b::rs) (.leaf a) trivial
      · rename_i d ds e
        obtain ⟨h₁,u⟩ := ih a ((b::rs).take (rs.length/2))
        obtain ⟨h₂,v⟩ := ih d ds
        refine ⟨link_ok h₁ h₂,?_⟩
        rw [link_rays,u,v,← e,List.cons_append,List.take_append_drop]

theorem create_ok {rs : List Ray} (h : 0 < rs.length) :
    (create rs).Valid ∧ (create rs).rays = rs := by
  cases rs with
  | nil => simp at h
  | cons a rs => exact grow_ok _ _ _

theorem Tree.interval {t : Tree} (h : t.Valid) {z : Ray} (hz : z ∈ t.rays) :
    t.stats.low ≤ X z ∧ X z ≤ t.stats.high := by
  induction t with
  | leaf r =>
    simp only [rays,List.mem_singleton] at hz
    subst z
    exact ⟨le_rfl,le_rfl⟩
  | node s l r hl hr =>
    obtain ⟨rfl,h₁,h₂⟩ := h
    simp only [stats,Stats.plus,Stats.mkFull]
    rcases List.mem_append.mp hz with u|v
    · exact ⟨(min_le_left ..).trans (hl h₁ u).1,(hl h₁ u).2.trans (le_max_left ..)⟩
    · exact ⟨(min_le_right ..).trans (hr h₂ v).1,(hr h₂ v).2.trans (le_max_right ..)⟩

theorem Tree.size {t : Tree} (h : t.Valid) : t.stats.count = (t.rays.length:Int) := by
  induction t with
  | leaf r => rfl
  | node s l r hl hr =>
    obtain ⟨rfl,h₁,h₂⟩ := h
    rw [rays,List.length_append,Int.natCast_add,← hl h₁,← hr h₂]
    rfl

def isum {α : Type} (xs : List α) (f : α → Int) : Int := (xs.map f).sum

theorem isum_append {α : Type} (xs ys : List α) (f : α → Int) :
    isum (xs++ys) f = isum xs f + isum ys f := by simp [isum]

theorem isum_congr {α : Type} (xs : List α) {f g : α → Int} (h : ∀ x ∈ xs, f x = g x) :
    isum xs f = isum xs g := by rw [isum,isum,List.map_congr_left h]

theorem isum_add {α : Type} (xs : List α) (f g : α → Int) :
    isum xs (fun x => f x + g x) = isum xs f + isum xs g := List.sum_map_add

theorem isum_cast {α : Type} (xs : List α) (f : α → Int) :
    (isum xs f:ℝ) = total xs (fun x => (f x:ℝ)) := by
  simp [isum,total,Int.cast_list_sum,Function.comp_def]

theorem Tree.apply_eq {t : Tree} (h : t.Valid) (p : Poly) :
    t.stats.apply p = isum t.rays (fun r => p.eval (X r)) := by
  induction t with
  | leaf r => simp [stats,Stats.single,Stats.apply,rays,isum,Poly.eval];ring
  | node s l r hl hr =>
    obtain ⟨rfl,h₁,h₂⟩ := h
    rw [rays,isum_append,← hl h₁,← hr h₂]
    simp only [stats,Stats.plus,Stats.mkFull,Stats.apply]
    ring

end N18.Harmonic.Tiny
