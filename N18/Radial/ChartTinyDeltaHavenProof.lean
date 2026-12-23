import N18.Radial.ChartTinyDeltaHavenCompare

namespace N18.Radial.TinyNative.Delta.Haven
open Quick Current Moor
open Port (Line)
set_option maxHeartbeats 700000

theorem price_eq {d : ℕ} (e : ℤ) {ps : List Piece} (f g : Row Line) (j : Fin 3)
    {t : Moor.Tile} (h : Valid d ps t) :
    price d e ps f g j t =
    (ps.map fun p => Port.pair d e p.part p.left f p.right g j).sum := by
  unfold price
  dsimp only
  split
  · next hg =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hg
    split
    · next ho =>
      simp only [decide_eq_true_eq] at ho
      rw [h.total]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      have hx := h.box hg.1 p hp
      have hf := price_span (f.get j) (h.span p hp)
      have hh := price_span (g.get j) (h.span p hp)
      simp only [Piece.knot_pay,Port.pair,if_true,
        two_formula d (y:=p.right) (ordered _ _ (h.span p hp) ho) (hg.2.1.trans hh.1)
          (hf.2.trans hg.2.2.1) ⟨hx.1,hx.2.1⟩]
    split
    · next ho =>
      simp only [decide_eq_true_eq] at ho
      rw [h.total]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      have hy := (h.box hg.1 p hp).2.2
      have hf := price_span (f.get j) (h.span p hp)
      have hh := price_span (g.get j) (h.span p hp)
      simp only [Piece.knot_pay,Port.pair,Bool.false_eq_true,if_false]
      rw [two_swap,two_formula d (ordered _ _ (h.span p hp) ho)
        (hg.2.2.2.1.trans hf.1) (hh.2.trans hg.2.2.2.2) hy]
    rw [fold_total,zero_add]
    exact congrArg List.sum (List.map_congr_left (crossing_eq f g j h hg))
  rw [fold_total,zero_add]

theorem total_eq (d : ℕ) (m : Index ℤ) (v : ℤ) (b : Batch) (h : good d b) :
    total d (100*Current.unit d) m (Port.book m) v b = v+Moor.total d m b := by
  cases b with
  | one p => rw [total,Beacon.add_eq,Port.add_eq]; rfl
  | many i k ps t =>
    change Valid d ps t at h
    simp only [total,price_eq _ _ _ _ h,Moor.total,subtotal]

theorem sum_eq (d : ℕ) (m : Index ℤ) (bs : List Batch) (a : ℤ)
    (h : ∀ b ∈ bs, good d b) :
    bs.foldl (total d (100*Current.unit d) m (Port.book m)) a =
      a+(bs.map (Moor.total d m)).sum := by
  induction bs generalizing a with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons,total_eq _ _ _ _ (h b List.mem_cons_self),ih _ (fun t ht =>
      h t (List.mem_cons_of_mem _ ht)),List.map_cons,List.sum_cons,add_assoc]

theorem quote_eq (d : ℕ) (m : Index ℤ) (ps : List Slice) :
    quote d m (bunch d ps) = Moor.quote d m (bunch d ps) := by
  obtain ⟨h,_⟩ := bunch_eq d m ps [] (by simp)
  simp only [quote,Moor.quote,bunch,sum_eq d m _ _ h,Moor.sum_eq d m _ _ h]

theorem prepare_eq (U : Cells) (ps : List Vane.Pane) :
    prepare U ps = Moor.prepare U ps := by
  simp only [prepare,Moor.prepare,choose,Moor.choose,quote_eq]

end N18.Radial.TinyNative.Delta.Haven
