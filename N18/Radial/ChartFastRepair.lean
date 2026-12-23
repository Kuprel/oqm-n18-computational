import N18.Radial.ChartPackedTicket

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


variable {r : Fin 13 → ℕ} {k n : ℕ} (D : Board r k) (X : Field r k)
    (M : Market) (q : ℕ)

/-- Update individual insufficient prices from the actual rounded ledger.
The next pass rechecks the assignment, including any changed rank. -/
def raised (P V : Sheet (n+1)) : Sheet (n+1) :=
  Sheet.tabulate fun j i =>
    let p := P.atKey j i
    let d := V.atKey j i - p
    if d ≤ 0 then p else p+d+min (d/2) (p/100) + 100

def repair : ℕ → Sheet (n+1) → Bool
  | 0,P => payLower D X M P q
  | fuel+1,P =>
    let B := total D X P P 0 false
    let V := M.actual B q
    decide (B.errors = 0) && (P.passes V || repair fuel (raised P V))

theorem repair_ok {m : ℕ} {P : Sheet (n+1)} (h : repair D X M q m P = true) :
    ∃ W : Sheet (n+1), payLower D X M W q = true := by
  induction m generalizing P with
  | zero => exact ⟨P,h⟩
  | succ m ih =>
    rw [repair,Bool.and_eq_true,Bool.or_eq_true] at h
    rcases h with ⟨e,p|z⟩
    · exact ⟨P,by rw [payLower,Bool.and_eq_true]; exact ⟨e,p⟩⟩
    exact ih z

variable (I : Input) (c fuel : ℕ) (J : Edges.Store)

def mend (p : Test) :=
  match p.proof with
  | none => false
  | some T =>
    let H := Edges.prices D I (Word.encode (Pay.ratio c)) (Word.encode (Pay.ratio p.t)) false J
    repair D H M q fuel T.prior

theorem mend_ok (p : Test) (h : mend D M q I c fuel J p = true) :
    ∃ y : Test, y.t = p.t ∧ edgeScore D I M 0 0 q c false J y = true := by
  unfold mend at h
  split at h
  · contradiction
  · rename_i T _
    obtain ⟨W,hw⟩ := repair_ok _ _ _ _ h
    exact ⟨⟨p.t,some ⟨T.levels,W,0⟩⟩,rfl,hw⟩

variable (s : ℕ) (G : Batch.Engine) (B : Series.Block)

def recover (ps : List Test) :=
  let D := fresh (Lattice.design s)
  let I := fixedInput G B s
  let M := formMarket (G.A c)
  let J := Edges.load (I.sweeps.get 0).source
  ps.all (mend D M q I c fuel J)

theorem recover_ok (ts : List ℕ) (ps : List Test) (e : ps.map Test.t = ts)
    (h : recover q c fuel s G B ps = true) : ForTilts s 0 q c false G B ts := by
  intro t ht
  rw [← e] at ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  unfold recover at h
  obtain ⟨y,hy,ok⟩ := mend_ok _ _ _ _ _ _ _ p (List.all_eq_true.mp h p hp)
  have a : edgeGroup s 0 q c false G B [y] = true := by
    simp only [edgeGroup,List.all_cons,List.all_nil,Bool.and_true]
    exact ok
  exact edgeGroup_ok s 0 q c false G B [p.t] [y] (by simp only [List.map_cons,
    List.map_nil,hy]) a _ (List.mem_singleton.mpr rfl)

end N18.Radial.Fast
