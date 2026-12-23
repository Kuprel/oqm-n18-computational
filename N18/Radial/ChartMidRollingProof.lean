import N18.Radial.ChartMidRollingSum
import N18.Radial.ChartMidSecantProof

namespace N18.Radial.TinyNative.Delta.Quick.Rolling

theorem repeatStep_eq (t : Vec) (U : Cells) (n : Nat) (c : Values) (bs : List Clip) (y : Prices)
    (h : ∀ i, entry y i = grants i bs) :
    repeatStep t U n c bs y = Slopes.runPeel t U n c bs := by
  induction n generalizing c bs y with
  | zero => rfl
  | succ n ih =>
    have e : stock c y = fastStock c bs := by
      simp only [stock,fastStock,h,sum_eq]
    let p := ask (cost t U (fastStock c bs))
    obtain ⟨a,b⟩ := fold_eq (Slopes.book p) bs ⟨y,[]⟩
    have out : (advance y p bs).out.reverse = Slopes.prune p bs := by
      rw [advance,a]
      simp [Slopes.prune]
    have hs (i : Axis) :
        entry (advance y p bs).total i = grants i (Slopes.prune p bs) := by
      rw [advance,b]
      simp [h,Slopes.prune]
    rw [repeatStep,e,Slopes.runPeel]
    change repeatStep t U n (fastStock c bs) (advance y p bs).out.reverse
      (advance y p bs).total = Slopes.runPeel t U n (fastStock c bs) (Slopes.prune p bs)
    rw [out]
    exact ih _ _ _ hs

theorem runPeel_eq (t : Vec) (U : Cells) (n : Nat) (c : Values) (bs : List Clip) :
    runPeel t U n c bs = Quick.runPeel t U n c bs := by
  rw [runPeel,repeatStep_eq t U n c bs _ (sum_eq bs),Slopes.runPeel_eq]

theorem retainedClips_eq (x : Desk) (n : Nat) (bs : List Clip) :
    retainedClips x n bs = Quick.retainedClips x n bs :=
  runPeel_eq ..

end N18.Radial.TinyNative.Delta.Quick.Rolling
