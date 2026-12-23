import N18.Radial.ChartMidSprig
import N18.Radial.ChartMidPineProof

namespace N18.Radial.Fast.Sprig

open ShortProduct

theorem down_ok (a : Int64) : (down a).toInt = a.toInt / 2 := by
  rw [down,← Int64.toInt_toBitVec,Int64.toBitVec_shiftRight,
    BitVec.toInt_sshiftRight',Int64.toInt_toBitVec,Int.shiftRight_eq_div_pow]
  rfl

theorem upper_ok (b : Int64) (h : Bolt.light b = true) :
    (upper b).toInt = -((-b.toInt)/2) := by
  rw [Bolt.light_eq] at h
  have e := light_iff.mp h
  have d := down_ok (-b)
  rw [(light_neg h).1] at d
  rw [upper,neg_eq _ (by omega),d]

theorem head_ok (l h a b : Int64) (t : (Bolt.light l && Bolt.light h && Bolt.light b) = true) :
    Raw.mk (l+down a).toInt (h+upper b).toInt =
      (Raw.mk l.toInt h.toInt).plus ((Raw.mk a.toInt b.toInt).divBy 2) := by
  simp only [Bool.and_eq_true,Bolt.light_eq] at t
  have hl := light_iff.mp t.1.1
  have hh := light_iff.mp t.1.2
  have hb := light_iff.mp t.2
  have ha := a.le_toInt
  have ha' := a.toInt_lt
  rw [Int64.toInt_add,down_ok,Int.bmod_eq_of_le (by omega) (by omega),
    Int64.toInt_add,upper_ok _ t.2,Int.bmod_eq_of_le (by omega) (by omega)]
  rfl

theorem carry_eq (l h : Int64) (r : Row) (q : List Raw)
    (e : decode (carry l h r) = some q) :
    ∃ p, decode r = some p ∧ q = Raw.carry true ⟨l.toInt,h.toInt⟩ p := by
  induction r generalizing l h q with
  | fail => simp [carry,decode] at e
  | stop =>
    simp [carry,decode] at e
    exact ⟨[],rfl,e.symm⟩
  | step a b r ih =>
    rw [carry] at e
    split at e
    · next t =>
      dsimp only at e
      rw [decode] at e
      cases u : decode (carry (down a) (upper b) r) with
      | none => simp [u] at e
      | some s =>
        simp only [u,Option.some.injEq] at e
        obtain ⟨p,v,w⟩ := ih _ _ _ u
        refine ⟨Raw.mk a.toInt b.toInt :: p,?_,?_⟩
        · rw [decode,v]
        · have hb := (Bool.and_eq_true_iff.mp t).2
          rw [← e,w,head_ok _ _ _ _ t,down_ok,upper_ok _ hb]
          rfl
    · simp [decode] at e

theorem encoded (p q : List Raw) (e : decode (encode p) = some q) :
    q = Raw.shift true p := by
  induction p generalizing q with
  | nil =>
    simp [encode,decode] at e
    exact e
  | cons a p ih =>
    rw [encode] at e
    split at e
    · next h =>
      obtain ⟨r,s,t⟩ := carry_eq _ _ _ _ e
      rw [t,ih r s,h.1,h.2,Raw.shift]
    · simp [decode] at e

theorem shift_eq (p : List Raw) : shift p = Raw.shift true p := by
  rw [shift]
  split
  · exact encoded _ _ (by assumption)
  · rfl

theorem build_eq (ns : List ℕ) (p : List Raw) : build ns p = Branch.build ns p := by
  induction ns generalizing p with
  | nil => rfl
  | cons n ns ih =>
    simp only [build,Branch.build,shift_eq,ih]

end N18.Radial.Fast.Sprig
