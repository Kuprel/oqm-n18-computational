import N18.Radial.ChartTinyDeltaCurrent
import N18.Radial.ChartTinyArchBreezeRows

namespace N18.Radial.TinyNative.Delta


namespace Current
open Quick N18.Radial.TinyNative.Delta.Directed
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny
open Pole.Native (get_eq get_ofFn)
open Arch.Fleet (radix_q rat_mono)

theorem fold_divides (qs : List ℚ) (k : ℕ) (hk : 0 < k) :
    let u := qs.foldl (fun n q => Nat.lcm n q.den) k
    0 < u ∧ k ∣ u ∧ ∀ q ∈ qs, q.den ∣ u := by
  induction qs generalizing k with
  | nil => simp [hk]
  | cons q qs ih =>
    obtain ⟨hu,hv,ht⟩ := ih _ (Nat.lcm_pos hk q.den_pos)
    refine ⟨hu,dvd_trans (Nat.dvd_lcm_left _ _) hv,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact dvd_trans (Nat.dvd_lcm_right _ _) hv
    exact ht x hx

theorem common_pos (qs : List ℚ) : 0 < common qs := (fold_divides qs 1 (by decide)).1

theorem put_eq {qs : List ℚ} {q : ℚ} (h : q ∈ qs) :
    (put (common qs) q : ℚ) = q * common qs := by
  have hd : q.den ∣ common qs := (fold_divides qs 1 (by decide)).2.2 q h
  rw [put,Int.cast_mul,Int.cast_natCast,Ticks.num_eq,mul_assoc,← Nat.cast_mul,
    Nat.mul_div_cancel' hd]

theorem axes_mem (i : Axis) : i ∈ axes := by
  refine List.mem_flatMap.mpr ⟨i.1,List.mem_finRange _,List.mem_flatMap.mpr ⟨i.2.1,?_,
    List.mem_map.mpr ⟨i.2.2,List.mem_finRange _,rfl⟩⟩⟩
  cases i.2.1 <;> simp

def base (U : Cells) (ps : List Vane.Pane) := common (numbers U ps)

theorem base_pos (U : Cells) (ps : List Vane.Pane) : 0 < (base U ps : ℚ) :=
  Nat.cast_pos.mpr (common_pos _)

theorem grid_eq (U : Cells) (ps : List Vane.Pane) (i j : Axis) :
    (((grid (base U ps) U).get i).get j:ℚ) = U i j * base U ps := by
  rw [grid,get_eq,get_eq]
  exact put_eq (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨i,axes_mem _,List.mem_map.mpr ⟨j,axes_mem _,rfl⟩⟩))

theorem cap_eq {P : Vane.Pane} {ps : List Vane.Pane} (h : P ∈ ps) (U : Cells)
    {f : Key × ℚ} (hf : f ∈ P.e.caps) :
    (put (base U ps) f.2 : ℚ) = f.2 * base U ps :=
  put_eq (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨P,h,List.mem_append_left _ (List.mem_map.mpr ⟨f,hf,rfl⟩)⟩))

theorem mass_eq {P : Vane.Pane} {ps : List Vane.Pane} (h : P ∈ ps) (U : Cells)
    (j : Fin 3) :
    ((slice (base U ps) P).mass.get j:ℚ) = P.e.mass.get j * base U ps := by
  rw [slice,get_ofFn]
  exact put_eq (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨P,h,List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)⟩))

end Current
end N18.Radial.TinyNative.Delta
