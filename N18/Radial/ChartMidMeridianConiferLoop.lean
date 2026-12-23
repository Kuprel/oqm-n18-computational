import N18.Radial.ChartMidMeridianConifer
import N18.Radial.ChartMidMeridianLanternLoop

namespace N18.Radial.TinyNative.Delta.Meridian.Conifer
open Lantern
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole

set_option maxHeartbeats 700000
set_option maxRecDepth 8192

theorem some_tail (bank : Mint.Board) (l r : ℚ) (w : Tariff) (s : Tally.State)
    (n : ℕ) : ∃ j, (advance bank l r w s n).1 = tail bank l r w s j := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨k,e⟩ := ih
    unfold advance
    dsimp only
    split
    · exact ⟨k,e⟩
    exact ⟨k+1,congrArg (FastMint.tick bank l r w) e⟩

theorem apply_eq (bank : Mint.Board) (l r : ℚ) (ws : List Tariff) {s : Tally.State}
    (h : Tally.Valid s) (n : ℕ) :
    Tally.Valid (apply bank l r ws s n) ∧
    ∃ j, Tally.view (apply bank l r ws s n) =
      plain bank l r (global ws) (Tally.view s) j := by
  have e : (tabulate (global ws)).get = global ws := funext (Native.get_eq _)
  obtain ⟨k,hk⟩ := some_tail bank l r (global ws) s n
  rw [apply,e,hk]
  exact ⟨(tail_eq _ _ _ _ h k).1,k,(tail_eq _ _ _ _ h k).2⟩

theorem larger {us vs : List Tariff} (h : us ⊆ vs) (i : Axis) : global us i ≤ global vs i := by
  induction us with
  | nil =>
    change (0 : ℚ) ≤ global vs i
    clear h
    induction vs with
    | nil => exact le_rfl
    | cons v vs ih => exact le_max_of_le_right ih
  | cons u us ih =>
    exact max_le (upper (h (List.mem_cons_self ..)) i)
      (ih (fun _ hi => h (List.mem_cons_of_mem _ hi)))

theorem finish_eq (U : Cells) (l r : ℚ) (ws : List Tariff) (s : Tally.State) :
    Tally.finish U l r (tabulate (global ws)).get s =
    Route.finish U l r (global ws) (Tally.view s) := by
  have e : (tabulate (global ws)).get = global ws := funext (Native.get_eq _)
  rw [e]
  rfl

end N18.Radial.TinyNative.Delta.Meridian.Conifer
