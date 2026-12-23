import N18.Radial.ChartMidMeridianLantern
import N18.Radial.ChartLatitudeMeridianMintSpeed

namespace N18.Radial.TinyNative.Delta.Meridian.Lantern
open Tally Shifted
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

variable {ws : List Tariff} {w : Tariff}

theorem upper (hw : w ∈ ws) (i : Axis) : w i ≤ global ws i := by
  induction ws with
  | nil => simp at hw
  | cons v vs ih =>
    rw [global,List.foldr_cons]
    rcases List.mem_cons.mp hw with rfl | h
    · exact le_max_left ..
    exact le_max_of_le_right (ih h)

theorem zero (hw : ∀ v ∈ ws, ∀ i : Axis, 9 ≤ i.1.val → v i = 0)
    (i : Axis) (hi : 9 ≤ i.1.val) : global ws i = 0 := by
  induction ws with
  | nil => rfl
  | cons v vs ih =>
    have a := ih (fun u hu => hw u (List.mem_cons_of_mem _ hu))
    change max (v i) (global vs i) = 0
    rw [a,hw v (List.mem_cons_self ..) i hi,max_self]

theorem tail_eq (bank : Mint.Board) (l r : ℚ) (w : Tariff) {s : State}
    (h : Valid s) (k : ℕ) :
    Valid (tail bank l r w s k) ∧
    view (tail bank l r w s k) = plain bank l r w (view s) k := by
  induction k with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    rw [tail,plain,← ih.2]
    exact FastMint.tick_ok bank l r w _ ih.1

theorem assessed {t c : Vec} {U : Cells} {b : Balance.ListBook}
    {n k : ℕ} (h : accept t c U b ws n k = true) (hw : w ∈ ws) :
    check t c U b ws n k w = true := by
  have hw' : (tabulate w).get = w := funext (Native.get_eq w)
  have hg : (tabulate (global ws)).get = global ws := funext (Native.get_eq _)
  simp only [accept,hg] at h
  have r := List.all_eq_true.mp h _ hw
  have e := FastMint.loop_ok (Mint.board t U) c b (global ws) n
  simp only [test,hw'] at r
  rw [check,← e.2,← (tail_eq _ _ _ _ e.1 _).2]
  exact r

end N18.Radial.TinyNative.Delta.Meridian.Lantern
