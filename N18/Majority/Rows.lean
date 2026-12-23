import N18.Majority.Scan

/-! # Reading the stored node and the charge at a given index -/
noncomputable section
namespace N18.Majority
open Wheel
open Harmonic (Ray Beam Tilt)
variable {m : ℕ} [NeZero m] {rs : List Ray}

def nodes (rs : List Ray) := (rs.map mkNode).toArray

@[simp] theorem count_nodes (rs : List Ray) : (nodes rs).size = rs.length := by simp [nodes]

theorem read_array {α : Type} (a : Array α) {k : ℕ} (hk : k < a.size) (x : α) :
    a.getD k x = a[k] := (Array.getElem_eq_getD x).symm

theorem read_node {k : ℕ} (h : k < rs.length) :
    (nodes rs).getD k default = mkNode (rs.getD k default) := by
  rw [read_array _ (by rwa [count_nodes] : k < (nodes rs).size),List.getD_eq_getElem _ _ h]
  simp [nodes]

theorem read_ray (hr : rs.length = 2*m) (i : CircleIx m) :
    (nodes rs).getD (folded i) default = mkNode (raw rs i) :=
  read_node (by rw [hr];exact folded_lt i)

theorem read_answer (hr : rs.length = 2*m) (b : Beam) (i : CircleIx m) :
    ((nodes rs).map fun p => answer b p.pt).getD (folded i) default = reply b (raw rs i) := by
  have h : folded i < (nodes rs).size := by rw [count_nodes,hr];exact folded_lt i
  rw [read_array _ (by simpa using h),Array.getElem_map,Array.getElem_eq_getD default,
    read_ray hr,same_reply]

theorem Scan.row (a : Scan m) (s : Bool) (hr : a.rs.length = 2*m) :
    (a.strip s).row = chargeRow a.hat (nodes a.rs) (rowLength m a.full) a.price := by
  simp only [Strip.row,strip,List.map_map,chargeRow,count_nodes,hr]
  congr 1
  apply List.map_congr_left
  intro k hk
  have h : k < 4*m := (List.mem_range.mp hk).trans_le a.length_le
  change Item.mk (mkNode (raw a.rs (k:CircleIx m))) (a.price (k:CircleIx m).val) = _
  rw [← read_ray hr,folded,ZMod.val_natCast_of_lt h]

theorem north_row_eq (v : Model) (t : Tilt) (p : North) (rs : List Ray) :
    northRow v t (rs.map mkNode) p =
      ⟨p.h,(List.range rs.length).map fun k =>
        ⟨mkNode (rs.getD k default),amountFor false (light v t p.b) (rs.getD k default)⟩⟩ := by
  simp only [northRow,List.map_map]
  congr 1
  apply List.ext_getElem
  · simp
  intro k h k'
  have hk : k < rs.length := by simpa using h
  simp [List.getElem?_eq_getElem hk,same_reply,amountFor]

def northScan (v : Model) (t : Tilt) (p : North) (rs : List Ray) (u : CircleIx m → ℝ) : Scan m :=
  ⟨rs,p.h,false,fun k => amountFor false (light v t p.b) (rs.getD (halfIndex (2*m) k) default),u⟩

theorem scan_north (hr : rs.length = 2*m) (v : Model) (t : Tilt) (p : North)
    (u : CircleIx m → ℝ) (s : Bool) :
    northRow v t (rs.map mkNode) p = ((northScan v t p rs u).strip s).row := by
  rw [north_row_eq,Scan.row _ _ hr]
  simp only [chargeRow,northScan,rowLength,count_nodes,hr,Bool.false_eq_true,↓reduceIte]
  congr 1
  apply List.map_congr_left
  intro k hk
  have h := List.mem_range.mp hk
  rw [halfIndex,if_pos h,read_node (hr.symm ▸ h)]

omit [NeZero m] in
theorem fee_north (v : Model) (t : Tilt) (p : North) (u : CircleIx m → ℝ) (i : CircleIx m) :
    (northScan v t p rs u).fee i = amountFor false (light v t p.b) (raw rs i) := rfl

#print axioms scan_north
end N18.Majority
