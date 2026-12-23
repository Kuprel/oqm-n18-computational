import N18.Radial.ChartLatitudeMeridianAdaptive

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.CreditCache
open Tiny.Focus Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack RoutePack
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian Joint Joint.Signed
open Tiny.Pole
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def base : ℚ := 10000000000000000000000000

theorem base_pos : 0 < base := by norm_num [base]

structure Row where
  l : ℚ
  r : ℚ
  rate : Bool → TinyNative.Axis → ℕ

def Row.view (v : Row) : FareRow :=
  ⟨v.l,v.r,fun b i => (v.rate b i : ℚ) / base⟩

def raise (q : ℚ) := ⌈q * base⌉.toNat

@[noinline] def prepare (w : FareRow) : Row :=
  let table := fun b => TinyNative.cache fun i => raise (w.fees b i)
  let f := table false
  let g := table true
  ⟨w.l,w.r,fun b => if b then g.val else f.val⟩

theorem prepare_valid {w : FareRow} (h : w.valid) : (prepare w).view.valid := by
  intro T b
  refine (h T b).widen ?_
  intro i
  apply Rat.cast_le.mpr
  apply (le_div_iff₀ base_pos).mpr
  suffices w.fees b i * base ≤ (raise (w.fees b i) : ℚ) by
    cases b <;> simpa only [prepare,Native.cache_eq,Bool.false_eq_true,↓reduceIte] using this
  apply (Int.le_ceil _).trans
  have h0 : ⌈w.fees b i * base⌉ ≤ ((raise (w.fees b i) : ℕ) : ℤ) := by
    unfold raise
    omega
  exact_mod_cast h0

def join (p q : Row) : Row :=
  if q.l ≤ p.r then ⟨p.l,q.r,fun b i => max (p.rate b i) (q.rate b i)⟩ else p

theorem join_valid {p q : Row} (hp : p.view.valid) (hq : q.view.valid) :
    (join p q).view.valid := by
  unfold join
  split
  next he =>
    have h := hp.combine hq he
    intro T b
    refine (h T b).widen ?_
    intro i
    apply Rat.cast_le.mpr
    apply max_le
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) base_pos.le
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) base_pos.le
  exact hp

def group : List Row → Row
  | [] => prepare (byHeight DeltaBase.row)
  | a :: as => as.foldl join a

theorem group_valid {rows : List Row} (h : ∀ r ∈ rows, r.view.valid) :
    (group rows).view.valid := by
  have k : ∀ (as : List Row) (a : Row), a.view.valid → (∀ r ∈ as, r.view.valid) →
      (as.foldl join a).view.valid := by
    intro as
    induction as with
    | nil => simp
    | cons b as ih =>
      intro a ha hs
      rw [List.foldl_cons]
      exact ih _ (join_valid ha (hs b (List.mem_cons_self ..)))
        (fun r hr => hs r (List.mem_cons_of_mem _ hr))
  cases rows with
  | nil => exact prepare_valid (byHeight_valid DeltaBase.done separated)
  | cons a as =>
    exact k as a (h a (List.mem_cons_self ..))
      (fun r hr => h r (List.mem_cons_of_mem _ hr))

def choose (rows : List Row) (l : Array SliceIndex) (j : ℕ) :=
  let t := l[j]?.getD ⟨0,1⟩
  group ((rows.drop t.start).take t.count)

@[noinline] def select (n : ℕ) (f : ℕ → Row) : TinyNative.Box (ℕ → Row) :=
  let a := Array.ofFn fun i : Fin (n+1) => f i
  ⟨fun j => if h : j < n+1 then a[j]'(by simpa only [a,Array.size_ofFn] using h) else f j⟩

theorem select_eq (n : ℕ) (f : ℕ → Row) : (select n f).val = f := by
  funext j
  simp [select]

def cost (P : PatchBox) (n : ℕ) (A : ℕ → Row) (b : Bool) (i : TinyNative.Axis) :=
  (2/((n+1:ℕ):ℚ)/(1-P.large^2)) *
    ((((List.range (n+1)).map fun j => (A j).rate b i).sum:ℕ) : ℚ) / base

theorem cost_eq (P : PatchBox) (n : ℕ) (A : ℕ → Row) (b : Bool) (i : TinyNative.Axis) :
    cost P n A b i = costAt P n (fun j => (A j).view) b i := by
  have e (ls : List ℕ) :
      ((((ls.map fun j => (A j).rate b i).sum:ℕ) : ℚ) / base) =
      (ls.map fun j => max 0 ((A j).view.fees b i)).sum := by
    induction ls with
    | nil => simp
    | cons a l ih =>
      have h : (0:ℚ) ≤ (A a).view.fees b i :=
        div_nonneg (Nat.cast_nonneg _) base_pos.le
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div,ih]
      rw [max_eq_right h]
      rfl
  unfold cost costAt
  rw [mul_div_assoc,e]

def totals (P : PatchBox) (n : ℕ) (A : ℕ → Row) (i : TinyNative.Axis) :=
  let f := blendBill (cost P n A false i) (cost P n A true i)
  max (f (P.small/(3/50))) (f (P.large/(3/50)))

def test (P : PatchBox) (n : ℕ) (A : ℕ → Row) (w : TinyNative.Axis → ℚ) :=
  fullCover P n (fun j => (A j).view) && Current.axes.all fun i =>
    decide (totals P n A i ≤ w i ∧ (9 ≤ i.1.val → w i = 0))

theorem test_eq (P : PatchBox) (n : ℕ) (A : ℕ → Row) (w : TinyNative.Axis → ℚ) :
    test P n A w = checks P n (fun j => (A j).view) w := by
  have ht : totals P n A = totalsAt P n (fun j => (A j).view) := by
    funext i
    unfold totals totalsAt
    rw [cost_eq,cost_eq]
  unfold test checks
  rw [ht]

def checked (rows : List Row) (a b n x : ℕ) (s : Stamp) :=
  let A := choose rows (decode (n+1) s.hints)
  test (patch x s.stop a b) n (select n A).val s.tariff

def valid (rows : List Row) (y a b n : ℕ) : ℕ → List Stamp → Bool
  | _, [] => false
  | x, s :: rest => checked rows a b n x s &&
    (if rest.isEmpty then decide (s.stop = y) else valid rows y a b n s.stop rest)

section
variable {rows : List Row} {x y a b n : ℕ} {s : Stamp}

theorem part (hv : ∀ q ∈ rows, q.view.valid)
    (h : checked rows a b n x s = true) :
    Joint.Sharing.Ready (patch x s.stop a b) [s.tariff] := by
  simp only [checked,select_eq,test_eq] at h
  refine ⟨?_,?_⟩
  · intro T hT ht r hr hb
    exact ⟨_,List.mem_singleton_self _,
      (checked_rates hT ht h (fun i _ => group_valid (fun r hr =>
        hv r (List.mem_of_mem_drop (List.mem_of_mem_take hr)))) hr hb).1⟩
  intro w hw i hi
  rw [List.mem_singleton.mp hw]
  rw [checks,Bool.and_eq_true] at h
  exact (of_decide_eq_true (List.all_eq_true.mp h.2 i (Current.axes_mem i))).2 hi


variable {ts : List Stamp}
theorem ready (hv : ∀ q ∈ rows, q.view.valid)
    (h : valid rows y a b n x ts = true) :
    Joint.Sharing.Ready (patch x y a b) (ts.map Stamp.tariff) := by
  induction ts generalizing x with
  | nil => simp [valid] at h
  | cons s rest ih =>
    rw [valid,Bool.and_eq_true] at h
    have p := part hv h.1
    rcases h with ⟨_,h⟩
    split at h
    · next he =>
      have hr := List.isEmpty_iff.mp he
      rw [hr,List.map_cons,List.map_nil,← of_decide_eq_true h]
      exact p
    have q := ih h
    rw [List.map_cons]
    constructor
    · intro T hT ht r hr hb
      rcases le_total T.t ((s.stop/1000000:ℚ):ℝ) with u|u
      · have z : (patch x s.stop a b).contains T := ⟨⟨hT.1.1,u⟩,hT.2⟩
        obtain ⟨w,hw,hf⟩ := p.1 T z ht r hr hb
        exact ⟨w,List.mem_cons.mpr (.inl (List.mem_singleton.mp hw)),hf⟩
      have z : (patch s.stop y a b).contains T := ⟨⟨u,hT.1.2⟩,hT.2⟩
      obtain ⟨w,hw,hf⟩ := q.1 T z ht r hr hb
      exact ⟨w,List.mem_cons_of_mem _ hw,hf⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|u
    · exact p.2 _ (List.mem_singleton_self _)
    exact q.2 _ u



end
open SignedPack
def trial (rows : List Row) (U : TinyNative.Cells) (bank : Mint.Board)
    (x y a b n : ℕ) (ts : List Stamp) (s : ℕ) (ns : List ℕ) :=
  decide (y < 990000) && valid rows y a b n x ts &&
    proofAt U bank x y a b ts s ns

def trySplit (rows : List Row) (U : TinyNative.Cells) (bank : Mint.Board)
    (a b n : ℕ) (ns : List ℕ) : List ℕ → ℕ → ℕ → List Stamp → Bool
  | [], _, _, _ => false
  | s::ss, x, y, ts =>
    trial rows U bank x y a b n ts s ns ||
    (if ss.isEmpty then false else
      trySplit rows U bank a b n ns ss x (middle x ts) (ts.take (ts.length/2)) &&
      trySplit rows U bank a b n ns ss (middle x ts) y (ts.drop (ts.length/2)))

def chain (rows : List Row) (U : TinyNative.Cells) (bank : Mint.Board)
    (y a b n : ℕ) (ss ns : List ℕ) : ℕ → List Section → Bool
  | _, [] => false
  | x, u :: us => trySplit rows U bank a b n ns ss x u.stop u.ts &&
    (if us.isEmpty then decide (u.stop = y) else chain rows U bank y a b n ss ns u.stop us)

def adaptive (rows : List FareRow) (x y a b n : ℕ) (ss ns : List ℕ) (us : List Section) :=
  let U := matrix a b
  chain (rows.map prepare) U.read (board U.read) y a b n ss ns x us

variable {x y a b n : ℕ} {ns ss : List ℕ} {ts : List Stamp} {rows : List Row}

theorem wholePiece (hv : ∀ q ∈ rows, q.view.valid)
    (h : trial rows (matrix a b).read (board (matrix a b).read) x y a b n ts s ns = true) :
    Latitude.Dawn.Done x y a b := by
  obtain ⟨t,hf⟩ := proofAt_eq (x:=x) (y:=y) (a:=a) (b:=b) (ts:=ts) (s:=s) (ns:=ns)
  simp only [trial,Bool.and_eq_true,hf] at h
  exact wholeRegion (P := patch x y a b) rfl (of_decide_eq_true h.1.1)
    h.2 (ready hv h.1.2)

theorem splitOk (hv : ∀ q ∈ rows, q.view.valid)
    (h : trySplit rows (matrix a b).read (board (matrix a b).read) a b n ns ss x y ts = true) :
    Latitude.Dawn.Done x y a b := by
  induction ss generalizing x y ts with
  | nil => simp [trySplit] at h
  | cons s ss ih =>
    rw [trySplit,Bool.or_eq_true] at h
    rcases h with h|h
    · exact wholePiece hv h
    split at h
    · contradiction
    rw [Bool.and_eq_true] at h
    exact Latitude.Dawn.above (b := middle x ts) (ih h.1) (ih h.2)

theorem adaptiveOk {rows : List FareRow} (hv : ∀ q ∈ rows, q.valid) (n : ℕ) (ss ns : List ℕ) (us : List Section)
    (h : adaptive rows x y a b n ss ns us = true) : Latitude.Dawn.Done x y a b := by
  have hp : ∀ q ∈ rows.map prepare, q.view.valid := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    exact prepare_valid (hv z hz)
  unfold adaptive at h
  induction us generalizing x with
  | nil => simp [chain] at h
  | cons u us ih =>
    rw [chain,Bool.and_eq_true] at h
    obtain ⟨hc,h⟩ := h
    have p : Latitude.Dawn.Done x u.stop a b := splitOk hp hc
    split at h
    · rw [← of_decide_eq_true h]
      exact @p
    intro p₀ t E hp hq ht hr hu he
    exact Latitude.Dawn.above (b := u.stop) p (ih h) hp hq ht hr hu he


end Chart.First.Inland.CreditCache
end
end N18.Interpolation.LabelLaw.Ball
