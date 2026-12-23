import N18.Radial.ChartRimNativeArc
import N18.Radial.ChartTinyNativeBoard

namespace N18.Radial.TinyNative.Rim

open Cap

def allowed (D : Key → Node) (U : Cells) :=
  all fun i => all fun j =>
    decide (U i j = U j i ∧ U i (swap j) = U i j ∧
      (9 ≤ j.1.val → U i j ≤ (if (D j.1).s then 60 else 1)*(if i.1.val < 9 then (D i.1).m else 0)))

def check (D : Key → Node) (base top : List Entry) (l u : Rat)
    (G : Guide) (P Q : Book) (bs : List Arc) (t p : Vec) (n : Nat) :=
  let d := stash D
  let U := board d.val base top l u
  allowed d.val U.read &&
    Cap.finish U.read (stash p).val (Cap.peel (stash t).val U.read n (build d.val G P Q bs))

end N18.Radial.TinyNative.Rim
