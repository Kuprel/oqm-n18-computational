import N18.Radial.ChartMidMeridianHarborBill
import N18.Radial.ChartMidMeridianParkScout

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.HarborPack
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers Tiny.Focus Tiny.Focus.LatitudeBand.Grid


open RoutePack TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian Chart.Tiny.Focus.Ledger
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000



open LanternPack

def card (x : ℕ) (k : ℕ) := x / (65536^k) % 65536

def select (rows : Harbor.Sheet) (x : ℕ) :=
  ((rows.drop (card x 0)).take (card x 3 + 1 - card x 0))

def reached (ss : Harbor.Sheet) (j k : ℕ) (P : PatchBox) (w : Axis → ℚ) :=
  match ss[0]?, ss[j]?, ss[k]?, ss.getLast?, ss[j/2]?, ss[(k+ss.length-1)/2]? with
  | some u, some v, some a, some b, some p, some q =>
      Harbor.verify P ⟨ss,⟨u.span.left,v.span.right,a.span.left,b.span.right⟩,p,q⟩ w
  | _, _, _, _, _, _ => false

def checked (rows : Harbor.Sheet) (a b _n x : ℕ) (s : Stamp) :=
  reached (select rows s.hints) (card s.hints 1 - card s.hints 0)
    (card s.hints 2 - card s.hints 0) (patch x s.stop a b) s.tariff

def valid (rows : Harbor.Sheet) (y a b n : ℕ) : ℕ → List Stamp → Bool
  | _, [] => false
  | x, s :: rest => checked rows a b n x s &&
    (if rest.isEmpty then decide (s.stop = y) else valid rows y a b n s.stop rest)

variable {rows : Harbor.Sheet} {x y a b n : ℕ} {ts : List Stamp} {s : Stamp}

theorem part (hv : ∀ q ∈ rows, Paid q) (h : checked rows a b n x s = true) :
    Joint.Sharing.Ready (patch x s.stop a b) [s.tariff] := by
  have he : ∀ q ∈ select rows s.hints, Paid q := fun q hq =>
    hv q (List.mem_of_mem_drop (List.mem_of_mem_take hq))
  unfold checked reached at h
  split at h
  · refine ⟨?_,?_⟩
    · intro T hT ht r hr hb
      exact ⟨_,List.mem_singleton_self _,(Harbor.cleared hT ht h he hr hb).1⟩
    intro w hw i hi
    rw [List.mem_singleton.mp hw]
    rw [Harbor.verify,Bool.and_eq_true] at h
    exact (of_decide_eq_true (List.all_eq_true.mp h.2 i (Current.axes_mem i))).2 hi
  contradiction

theorem ready (hv : ∀ q ∈ rows, Paid q)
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


end Chart.First.Inland.HarborPack
end
end N18.Interpolation.LabelLaw.Ball
