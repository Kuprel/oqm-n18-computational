import N18.Radial.ChartMidMeridianGatePrice

namespace N18.Radial.TinyNative.Delta.Meridian.Gate
open Shifted Quick Fast
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_pos cube_pos upDiv_ge lo hi lo_le rat_mono le_up)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem guarantee (a : Balance.Pair) (b : Band) (r : Meter.Rate) (t : Balance.Ticket)
    (hx : 0 ≤ r.x) (lx : r.x ≤ radix)
    (hl : -radix ≤ min r.lon.a r.lon.b) (hu : max r.lon.a r.lon.b ≤ radix)
    {s : Stamp} (h : prepare b t = some s) (ok : good (ready a) s = true) :
    t.gap*b.high ≤ rat (Balance.bill r a t) := by
  apply le_trans (b:=rat (Balance.due r a.left t.small)) _ (rat_mono (le_max_left ..))
  unfold prepare at h
  dsimp only at h
  split at h
  · next hd =>
    obtain ⟨hc,hn,hp⟩ := hd
    simp only [Option.some.injEq] at h
    subst s
    rw [Balance.due,Balance.gross]
    apply cheap _ hc
    · intro he
      have e : t.small = [] := List.map_eq_nil_iff.mp he
      simp [e] at hn
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    refine ⟨of_decide_eq_true (List.all_eq_true.mp hp _ hi),?_⟩
    rw [good] at ok
    have m := List.all_eq_true.mp ok _ (List.mem_map_of_mem hi)
    simp only [decide_eq_true_eq,ready,get_ofFn] at m
    exact meet a.left hx lx hl hu _ _ m
  contradiction

theorem limit_eq (a : Balance.Pair) (b : Band) (r : Meter.Rate) (t : Balance.Ticket)
    (h : t.gap*b.high ≤ rat (Balance.bill r a t)) :
    Balance.limit b.low b.high r a t = b.high := by
  rw [Balance.limit]
  split
  · next e =>
    exact min_eq_left ((le_div_iff₀ e).mpr (by rw [mul_comm]; exact h))
  rw [if_neg (not_lt.mpr h)]

theorem enough (a : Balance.Pair) (z : Balance.Cell)
    (ok : permit (ready a) (reserve z) = true) : Balance.ceiling a z = z.info.band.high := by
  unfold reserve at ok
  dsimp only at ok
  split at ok
  · next hh =>
    obtain ⟨hx,lx,hl,hu⟩ := hh
    cases hf : prepare z.info.band z.flat with
    | none => simp [hf,permit] at ok
    | some zs =>
      cases hg : prepare z.info.band z.rise with
      | none => simp [hf,hg,permit] at ok
      | some ys =>
        simp only [hf,hg,permit,good,List.all_append,Bool.and_eq_true] at ok
        have q := guarantee a _ z.rate z.flat hx lx hl hu hf ok.1
        have p := guarantee a _ z.rate z.rise hx lx hl hu hg ok.2
        simp only [Balance.ceiling,limit_eq a _ _ _ q,limit_eq a _ _ _ p,min_self]
  contradiction

theorem ceiling_eq (a : Balance.Pair) (z : Balance.Cell) :
    ceiling (ready a) z (reserve z) = Balance.ceiling a z := by
  rw [ceiling]
  split
  · next h => exact (enough a z h).symm
  exact Wave.ceiling_eq ..

end N18.Radial.TinyNative.Delta.Meridian.Gate
