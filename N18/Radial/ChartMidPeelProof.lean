import N18.Radial.ChartMidPeel

namespace N18.Radial.TinyNative.Delta.Quick.Shared

theorem dot_eq (x y : Int) (v : Row Int) : (terms x y).dot v = pair x y v := by
  simp only [terms,Terms.dot,pair,Int.mul_assoc]

theorem price_eq (x y : Int) (v : Row Int) : (quotes x y).price v = price x y v := by
  simp only [Quotes.price,quotes,dot_eq,price]

theorem upper_eq (b : Clip) (p : Prices) : (rule b).upper p = b.k.upper p := by
  simp only [Rule.upper,rule,price_eq,Basis.upper]

theorem cull_eq (b : Clip) (p : Prices) :
    (rule b).cull p = (b.cull p).map rule := by
  have e : cutAt (rule b).clip.l (rule b).clip.u (rule b).clip.f ((rule b).upper p) = b.cut p := by
    rw [upper_eq]
    rfl
  simp only [Rule.cull,Clip.cull,e]
  split <;> rfl

theorem cullAll_eq (p : Prices) (bs : List Clip) :
    cullAll p (bs.map rule) = (prune p bs).map rule := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold cullAll prune at *
    simp only [List.map_cons,List.filterMap_cons,cull_eq,ih]
    cases b.cull p <;> rfl

theorem total_eq (bs : List Clip) : total (bs.map rule) = sumMass bs := by
  simp only [total,List.foldl_map,rule,sumMass]

theorem stock_eq (c : Values) (bs : List Clip) :
    stock c (bs.map rule) = fastStock c bs := by
  simp only [stock,total_eq,fastStock]

theorem step_eq (t : Vec) (U : Cells) (n : Nat) (c : Values) (bs : List Clip) :
    step t U n c (bs.map rule) = (Quick.runPeel t U n c bs).map rule := by
  induction n generalizing c bs with
  | zero => rfl
  | succ n ih => simp only [step,stock_eq,cullAll_eq,ih,Quick.runPeel]

theorem runPeel_eq (t : Vec) (U : Cells) (n : Nat) (c : Values) (bs : List Clip) :
    runPeel t U n c bs = Quick.runPeel t U n c bs := by
  simp [runPeel,step_eq,Function.comp_def,rule]

theorem retainedClips_eq (x : Desk) (n : Nat) (bs : List Clip) :
    retainedClips x n bs = Quick.retainedClips x n bs :=
  runPeel_eq ..

end N18.Radial.TinyNative.Delta.Quick.Shared
