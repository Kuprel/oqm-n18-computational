import N18.Radial.ChartTinyDeltaSpray
import N18.Radial.ChartFirstInlandPassageProof

namespace N18.Radial.TinyNative.Delta.Scout
open Quick
set_option maxHeartbeats 240000
set_option maxRecDepth 8192

def near (k : ℕ) (a b : Values) :=
  every fun i =>
    let x := entry a i
    let y := entry b i
    decide (x ≤ y + 1/10000000 ∨ k*x ≤ (k+1)*y)

structure Past where
  used : ℕ
  stock : List Clip

def Past.more (p : Past) := {p with used := p.used+1}

def lowerPrice (p : Prices) (z : ℕ) :=
  create fun i => entry p i * z / (16:Int)

@[noinline] def proceed (t : Vec) (L : Queue.Lists) (S : Hull.Ledger)
    (width total eps : ℕ) :
    ℕ → Values → List Passage.Section → Prices → Prices → Past
  | 0,_,xs,_,_ => ⟨0,Passage.flatten xs⟩
  | n+1,c,xs,y,q =>
    let m := Rolling.stock c y
    if n+12 ≤ total && near eps c m then ⟨0,Passage.flatten xs⟩ else
    let p := Quick.ask (Hull.prices t L S m)
    if Passage.supports q p then
      let d := Passage.advance y p xs
      (proceed t L S width total eps n m d.out.reverse d.total q).more
    else
      let d := Mark.advance y p (Passage.flatten xs)
      let w := lowerPrice p width
      (proceed t L S width total eps n m (Passage.group w d.out.reverse) d.total w).more

@[noinline] def scout (d : Desk) (n : ℕ) (bs : List Clip) (width eps : ℕ) :=
  proceed d.t (Queue.lists d.t d.kernel) (Hull.book d.t d.kernel) width n eps n (seed d.c)
    (bs.map Passage.Section.openOne) (sumMass bs) (create fun _ => 10000000000000000000)



theorem correction (t : Vec) (L : Queue.Lists) (S : Hull.Ledger)
    (width total eps n : ℕ) (c : Values) (xs : List Passage.Section) (y q : Prices)
    (hx : Passage.Valid q xs) :
    ∃ j, (proceed t L S width total eps n c xs y q).stock =
      Hull.loop t L S j c (Passage.flatten xs) y := by
  induction n generalizing c xs y q with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    rw [proceed]
    split
    · exact ⟨0,rfl⟩
    dsimp only
    split
    · next hp =>
      obtain ⟨hv,hb,hm⟩ := Passage.advance_eq hp hx y
      obtain ⟨j,hj⟩ := ih (Rolling.stock c y) _ (Passage.advance y (Quick.ask (Hull.prices t L S (Rolling.stock c y))) xs).total _ hv
      refine ⟨j+1,?_⟩
      rw [Hull.loop]
      rw [← hb,← hm]
      exact hj
    · let m := Rolling.stock c y
      let p := Quick.ask (Hull.prices t L S m)
      let d := Mark.advance y p (Passage.flatten xs)
      let w := lowerPrice p width
      obtain ⟨j,hj⟩ := ih m _ d.total _ (Passage.valid_group w d.out.reverse)
      refine ⟨j+1,?_⟩
      rw [Hull.loop]
      rw [Passage.flatten_group] at hj
      exact hj

theorem peel_eq (d : Desk) (n : ℕ) (bs : List Clip) (width eps : ℕ) :
    ∃ j, (scout d n bs width eps).stock = Spray.peel d j bs := by
  let q := create fun _ => (10000000000000000000 : Int)
  have hv : Passage.Valid q (bs.map Passage.Section.openOne) := by
    simp [Passage.Valid,Passage.Good]
  have hb : Passage.flatten (bs.map Passage.Section.openOne) = bs := by
    clear hv
    induction bs with
    | nil => rfl
    | cons b bs ih => exact congrArg (b :: ·) ih
  obtain ⟨j,h⟩ := correction d.t (Queue.lists d.t d.kernel) (Hull.book d.t d.kernel)
    width n eps n (seed d.c) _ (sumMass bs) _ hv
  refine ⟨j,?_⟩
  rw [hb] at h
  rw [Spray.peel,Passage.retainedClips_eq,← Hull.retainedClips_eq]
  exact h

end N18.Radial.TinyNative.Delta.Scout
