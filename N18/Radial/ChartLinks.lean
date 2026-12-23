import N18.Radial.ChartInputs

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Bank
open N18.Interpolation.LabelLaw.Ball.Offers

structure Link where
  src : Fin 22
  dst : Fin 22
  coef : Coeff
  inbound : ℚ
  outbound : ℚ

def link (k : Bool) (q : Patch) : Link :=
  ⟨index (left q),index (right q),Coeff.fromPair k q,(q.a+q.b+q.c)*q.v.mass,
   (q.a+q.b+q.c)*q.u.mass⟩

def pick (i j : Fin 22) : List Link → Coeff
  | [] => Coeff.zero
  | e::es => if i = e.src ∧ j = e.dst then e.coef.plus (pick i j es) else pick i j es

def collect (i : Fin 22) : List Link → ℚ
  | [] => 0
  | e::es => (if i = e.src then e.inbound else 0) +
    (if i = e.dst then e.outbound else 0) + collect i es

theorem pick_eq (i j : Fin 22) (k : Bool) (ps : List Patch) :
    pick i j (ps.map (link k)) = lookup k i j ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,pick,lookup,ih,locate]
    split_ifs with h g j
    all_goals first | rfl | (exfalso; exact g h) | (exfalso; exact h j) | simp [Coeff.zero,Coeff.plus]

theorem collect_eq (i : Fin 22) (k : Bool) (ps : List Patch) :
    collect i (ps.map (link k)) = sumInc i ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,collect,sumInc,ih]
    rfl

def inspect (D : Inputs) (es : List Link) :=
  (D.amounts.size == 22 && D.pairs.size == 484) &&
  (List.finRange 22).all fun i =>
    close57 (D.amount i) (collect i es) &&
    (List.finRange 22).all fun j => (D.word i j).check ((pick i j es).plus (pick j i es))

theorem packed_test (D : Inputs) (k : Bool) (ps : List Patch) :
    D.test k ps = inspect D (ps.map (link k)) := by
  simp only [Inputs.test,inspect,collect_eq,pick_eq,packed]

end Chart.Bank
end
end N18.Interpolation.LabelLaw.Ball
