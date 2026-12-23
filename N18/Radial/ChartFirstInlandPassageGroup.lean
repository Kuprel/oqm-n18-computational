import N18.Radial.ChartFirstInlandPassageLock

namespace N18.Radial.TinyNative.Delta.Quick.Passage

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

def Good (q : Prices) : Section → Prop
  | .lock xs => ∀ b ∈ xs, sure q b = true
  | .openOne _ => True

def Valid (q : Prices) (xs : List Section) := ∀ u ∈ xs, Good q u

theorem valid_cons (q : Prices) (s : Section) (xs : List Section) :
    Valid q (s::xs) ↔ Good q s ∧ Valid q xs := by simp [Valid]

theorem flatten_add (q : Prices) (b : Clip) (xs : List Section) :
    flatten (add q b xs) = b :: flatten xs := by
  cases xs with
  | nil => by_cases h : sure q b = true <;> simp [add,h,flatten,unroll]
  | cons u xs => cases u <;> by_cases h : sure q b = true <;> simp [add,h,flatten,unroll]

theorem valid_add (q : Prices) (b : Clip) (xs : List Section) (h : Valid q xs) :
    Valid q (add q b xs) := by
  cases xs with
  | nil => by_cases e : sure q b = true <;> simp [add,e,Valid,Good]
  | cons u xs =>
    cases u <;> by_cases e : sure q b = true <;> simp [add,e,valid_cons,Good] at h ⊢ <;> exact h

theorem valid_group (q : Prices) (bs : List Clip) : Valid q (group q bs) := by
  induction bs with
  | nil => simp [group,Valid]
  | cons b bs ih => exact valid_add q b _ ih

theorem flatten_group (q : Prices) (bs : List Clip) : flatten (group q bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change flatten (add q b (group q bs)) = b :: bs
    rw [flatten_add,ih]

theorem valid_rev {q : Prices} {xs : List Section} (h : Valid q xs) :
    Valid q xs.reverse := fun u hu => h u (List.mem_reverse.mp hu)

def expand (d : Stage) : Rolling.Stage :=
  ⟨d.total,(flatten d.out.reverse).reverse⟩

theorem push (y : Prices) (x : Section) (xs : List Section) :
    expand ⟨y,x::xs⟩ = ⟨y,(unroll x).reverse ++ (flatten xs.reverse).reverse⟩ := by
  simp [expand,flatten]

variable {q p : Prices}

theorem hold (hp : supports q p = true) (xs : List Clip) (h : ∀ b ∈ xs, sure q b = true)
    (d : Rolling.Stage) :
    xs.foldl (Mark.update p (Slopes.book p) (Bounds.table p)) d =
      ⟨d.total,xs.reverse ++ d.out⟩ := by
  induction xs generalizing d with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons,steady hp (h b (List.mem_cons_self ..)),
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    simp

theorem one (hp : supports q p = true) {u : Section} (hu : Good q u)
    {d : Stage} (hd : Valid q d.out) :
    let y := update p (Slopes.book p) (Bounds.table p) d u
    Valid q y.out ∧ expand y =
      (unroll u).foldl (Mark.update p (Slopes.book p) (Bounds.table p)) (expand d) := by
  cases u with
  | lock xs =>
    change Valid q (.lock xs::d.out) ∧ expand ⟨d.total,.lock xs::d.out⟩ = _
    rw [valid_cons,push,unroll,hold hp xs hu]
    exact ⟨⟨hu,hd⟩,rfl⟩
  | openOne b =>
    simp only [update,unroll,List.foldl_cons,List.foldl_nil,Mark.update]
    split
    · split <;> simp [unroll,valid_cons,Good,hd,expand,flatten]
    simp [expand,hd]

theorem folded (hp : supports q p = true) (xs : List Section) (h : Valid q xs)
    (d : Stage) (hd : Valid q d.out) :
    let y := xs.foldl (update p (Slopes.book p) (Bounds.table p)) d
    Valid q y.out ∧ expand y =
      (flatten xs).foldl (Mark.update p (Slopes.book p) (Bounds.table p)) (expand d) := by
  induction xs generalizing d with
  | nil => exact ⟨hd,rfl⟩
  | cons u xs ih =>
    obtain ⟨hu,hx⟩ := (valid_cons ..).mp h
    obtain ⟨hv,hg⟩ := one hp hu hd
    have h₁ := ih hx _ hv
    rw [hg] at h₁
    simpa only [flatten,List.flatMap_cons,List.foldl_cons,List.foldl_append] using h₁

theorem advance_eq (hp : supports q p = true) {xs : List Section} (h : Valid q xs) (m : Prices) :
    let v := advance m p xs
    let u := Mark.advance m p (flatten xs)
    Valid q v.out.reverse ∧ flatten v.out.reverse = u.out.reverse ∧ v.total = u.total := by
  obtain ⟨hv,hg⟩ := folded hp xs h ⟨m,[]⟩ (by simp [Valid])
  have out := congrArg Rolling.Stage.out hg
  exact ⟨valid_rev hv,by simpa only [advance,Mark.advance,expand,List.reverse_reverse,flatten,List.reverse_nil,List.flatMap_nil] using congrArg List.reverse out,
    congrArg Rolling.Stage.total hg⟩

end N18.Radial.TinyNative.Delta.Quick.Passage
