import N18.Majority.QuoteTest

/-!
# Summing a price inequality over both tables

The fraction outside the cut pays the demand. The complementary
fraction pays the offer price. Their sum is bounded by the same
integer computation, with one ceiling per latitude row.
-/
noncomputable section
namespace N18.Majority
open Harmonic (H U M Tilt total total_add total_mul total_mul_left total_sum total_eq total_mono
  total_cons h_pos u_pos m_pos)

def dues (a : Bill) (i : Place) := ((lookup a i:ℤ):ℝ)/(6*U*H)

theorem payment_step (m : Model) (s : Bool) (δ : ℕ) {i : Place} (hi : i ∈ billed)
    (w : Quote) (a : Bill) {b : Strip} (hb : b.Ok) :
    b.avg (ask (bid m s δ i w) b) + dues a i ≤
      dues (addBill s (kernels s m δ) w a b.row) i := by
  have h := strip_bound m s δ hi w hb
  obtain ⟨h₁,h₂,_⟩ := in_billed hi
  unfold dues
  have hel : (decide (i.1.val < 13) && i.1.val != 0) = true := by simp [h₁,h₂]
  simp only [addBill,lookup_fill,hel,↓reduceIte,Strip.row,List.length_map,
    Int.cast_add,Int.cast_mul,Int.cast_natCast,add_div]
  rw [add_comm]
  exact add_le_add le_rfl h

theorem pay_running {n : ℕ} (m : Model) (s : Bool) (δ : ℕ) {i : Place} (hi : i ∈ billed)
    (w : Quote) (u : Volume (n+1)) (xs : List Strip) (h : Safe xs) (a : Ledger (n+1)) :
    expect xs (ask (bid m s δ i w)) + dues a.bill i ≤
    dues ((xs.map Strip.row).foldl (pay s (kernels s m δ) w u) a).bill i := by
  induction xs generalizing a with
  | nil => simp [expect]
  | cons b xs ih =>
    simp only [expect,total_cons,List.map_cons,List.foldl_cons]
    rw [add_comm (b.avg _),add_assoc]
    have h' : Safe xs := fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine le_trans ?_ (ih h' (pay s (kernels s m δ) w u a b.row))
    exact add_le_add le_rfl (payment_step m s δ hi w a.bill (h b List.mem_cons_self))

theorem expect_add (xs : List Strip) (f g : Strip → Pick → ℝ) :
    expect xs (fun b p => f b p + g b p) = expect xs f + expect xs g := by
  simp only [expect,Strip.avg,total_add,add_mul]

theorem expect_mul (xs : List Strip) (f : Strip → Pick → ℝ) (t : ℝ) :
    expect xs (fun b p => t*f b p) = t*expect xs f := by
  simp only [expect,Strip.avg,total_mul_left,mul_assoc]

theorem expect_sum {ι : Type} [Fintype ι] (xs : List Strip) (f : ι → Strip → Pick → ℝ) :
    expect xs (fun b p => ∑ i, f i b p) = ∑ i, expect xs (f i) := by
  simp only [expect,Strip.avg,total_sum,← Finset.sum_mul]

theorem inside_eq (xs : List Strip) (i : Place) :
    inside xs i = expect xs (fun b p => b.feat p i * (1-p.part)) := by
  have e (b : Strip) (p : Pick) : b.feat p i * (1-p.part) =
      b.feat p i + (-1)*(b.feat p i*p.part) := by ring
  simp only [inside,mass,outside,Pi.sub_apply,e,expect_add,expect_mul]
  rw [neg_one_mul,sub_eq_add_neg]

theorem expect_ask (xs : List Strip) (v : Vec) :
    expect xs (ask v) = due xs + pairing v (inside xs) := by
  unfold ask
  simp only [pairing,inside_eq,due,Finset.sum_mul,mul_assoc,expect_add,expect_sum,expect_mul]

theorem book_price {n : ℕ} (m : Model) (s : Bool) (δ : ℕ) {i : Place} (hi : i ∈ billed)
    (w : Quote) (u : Volume (n+1)) (xs : List Strip) (h : Safe xs) :
    due xs + pairing (bid m s δ i w) (inside xs) ≤
    dues (bookRows s (kernels s m δ) w u (xs.map Strip.row)).bill i := by
  have e := pay_running m s δ hi w u xs h (start (n+1))
  have z : dues (start (n+1)).bill i = 0 := by simp [dues,start,lookup]
  rw [z,add_zero,expect_ask] at e
  exact e

end N18.Majority
