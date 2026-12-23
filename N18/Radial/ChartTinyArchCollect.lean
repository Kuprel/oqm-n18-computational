import N18.Radial.ChartTinyArchCover
import N18.Radial.ChartTinyNativeRead

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


open Cap (mid twin swap)

def face (i : Axis) : Axis := (i.1,true,i.2.2)

@[simp] theorem entry_face {α : Type} (m : Shelf α) (i : Axis) :
    TinyNative.Delta.entry m (face i) = TinyNative.Delta.entry m i := rfl

theorem entry_create {α : Type} (f : Axis → α) (i : Axis) :
    TinyNative.Delta.entry (create f) i = f (face i) := by simp [TinyNative.Delta.entry,create,face,Native.get_ofFn]

theorem every_ok {f : Axis → Bool} (h : every f = true) (i : Axis) :
    f (face i) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h i.1 (List.mem_finRange _)) i.2.2 (List.mem_finRange _)

theorem vector_create (f : Axis → ℚ) (i : Axis) :
    vector (create f) i = f (face i) := by simp only [vector,entry_create]

theorem quote_eq {K : Rates} {U : Cells} (hu : Cap.symm K) (hs : ∀ i j, K i j = K j i)
    (h : Fits U K) (v : Values) (i : Axis) :
    vector (contract U v) i = quote K (vector v) i := by
  have he (j : Axis) : K (face i) j = K i j := by
    rcases i with ⟨i,b,m⟩
    cases b
    · change K (swap (i,false,m)) j = _
      rw [hs,hu j,hs]
    rfl
  simp only [contract,entry_create,Native.sum_eq,Rat.cast_sum,Rat.cast_mul,quote,vector]
  exact Finset.sum_congr rfl fun j _ => by rw [h (face i) j,he j]

theorem total_cons (B : Block) (bs : List Block) (i : Axis) :
    vector (TinyNative.Delta.totals (B::bs)) i = (B.mass i:ℝ) + vector (TinyNative.Delta.totals bs) i := by
  simp only [TinyNative.Delta.totals,vector_create,List.map_cons,List.sum_cons,Rat.cast_add]
  rfl

namespace Cover
variable {d : Table → ℝ} {D : Set Table} {bs : List Block}

theorem masses (h : Cover d D bs) (i : Axis) :
    Major D (mid i) (vector (TinyNative.Delta.totals bs) i) := by
  induction h with
  | nil z =>
    simp only [TinyNative.Delta.totals,vector_create,List.map_nil,List.sum_nil,Rat.cast_zero]
    exact Major.none (fun _ hx => (z hx).elim)
  | cons g _ sub ih =>
    rw [total_cons]
    exact (g.masses i).pair ih (fun _ hx => sub hx)

theorem gain (h : Cover d D bs) {w : Values} (hw : ∀ i, 0 < vector w i)
    (i : Axis) (a : ℝ) :
    Major D (balance (vector w) d i a) (fee a (events (bids bs w) i)/2) := by
  induction h with
  | nil z =>
    simp only [bids,List.map_nil,events,List.flatMap_nil,fee_nil,zero_div]
    exact Major.none (fun _ hx => (z hx).elim)
  | cons g _ sub ih =>
    rw [bids,List.map_cons,events,List.flatMap_cons,fee_append,add_div]
    exact (g.claim hw i a).pair ih (fun _ hx => sub hx)

theorem price (h : Cover d D bs) {w : Values} (hw : ∀ i, 0 < vector w i)
    (i : Axis) (a : ℝ) (hr : 0 < vector (charges bs w) i) :
    Major D (balance (vector w) d i a) (vector (charges bs w) i * a^2 / 2) := by
  let es := events (bids bs w) i
  have z : vector (charges bs w) i = (toQ (schedule es):ℝ) := by
    rw [charges,vector_create]
    rfl
  rw [z] at hr ⊢
  rw [toQ_real] at hr
  have hg : 0 < schedule es := by
    have v := (lt_div_iff₀ scale_pos).mp hr
    rw [zero_mul] at v
    exact_mod_cast v
  exact (h.gain hw i a).widen (div_le_div_of_nonneg_right (fee_scheduled hg a) (by norm_num))

end Cover

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
