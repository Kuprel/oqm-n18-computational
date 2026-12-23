import N18.Radial.ChartMidDispatchSlopeTrace

namespace N18.Radial.Fast.Refine.Latitude.LocalSplit

open Till (Note Bids Panel line branch row square)
open N18.Interpolation.LabelLaw.Ball.Chart
open Signal (neg)
open Dispatch (applied)
open Streaming (sort)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def view (q : Till.Panel) := Plain.raw (Till.panel q)

theorem keep_eq (q : Till.Panel) (i : Bool) :
    (!(neg q i)) = (view q).keep i := by
  apply Bool.eq_iff_iff.mpr
  simp [Signal.neg_eq,Till.scores_eq,view,Quad.keep]
  exact decide_eq_true_iff.symm

theorem inspect (q : Till.Panel) : Till.panel q = Porch.panel (view q) := by
  refine congrArg₂ Two.mk ?_ ?_ <;> refine congrArg₂ Two.mk ?_ ?_ <;> apply Timber.saved_eq <;> rfl

theorem next_eq (q : Till.Panel) (a b : Bool) :
    view (branch q (line q a) a b) = (view q).branch ((view q).midline a) a b := by
  change Plain.raw _ = _
  rw [Till.branch_eq,Till.line_eq,Plain.line_eq,Timber.line_eq,Plain.branch_eq,
    inspect,Porch.branch_eq,Plain.raw_eq,Porch.view_panel]
  rfl

variable {n : ℕ}

theorem post_ok (pay : ByRule.Rule n) (B : Book n) (W : Spacing)
    (d : Floor) (q : Till.Panel) (xs : Bids) :
    applied pay B (post W d q xs).toList =
      Latitude.pick pay W d (view q) (applied pay B xs.toList) := by
  rw [post,← Posting.pick_eq,Glen.pick_eq,keep_eq,keep_eq]
  simp only [applied,Vault.pick,Array.toList_push,List.foldl_append,List.foldl_cons,
    List.foldl_nil]
  rfl

end N18.Radial.Fast.Refine.Latitude.LocalSplit
