import N18.Radial.ChartMidAccurateGrid
import N18.Radial.ChartLayout
import N18.Radial.ChartPartition

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real Chart.Lattice Mesh

namespace Quilt
variable (G : Layout) (i : Fin 13)

def tile (j : Fin (G.rows i)) (k : Fin G.cols) : Pane :=
  ⟨G.row i j.val,G.row i (j.val+1),G.col k.val,G.col (k.val+1)⟩

def alpha (j : ℕ) := division (Lattice.tick i.val) (Lattice.tick (i.val+1)) j (G.rows i)
def phi (k : ℕ) := division 0 Fixed.Circle.pi57 k G.cols

def edges (j : Fin (G.rows i)) (k : Fin G.cols) : Edges :=
  ⟨alpha G i j.val,alpha G i (j.val+1),phi G k.val,phi G (k.val+1)⟩

theorem aligned (j : Fin (G.rows i)) (k : Fin G.cols) :
    (edges G i j k).Matches (tile G i j k) 2 :=
  ⟨division_near (capture_near (tick_ok _)) (capture_near (tick_ok _)) (G.rp i) j.isLt.le,
   division_near (capture_near (tick_ok _)) (capture_near (tick_ok _)) (G.rp i) j.isLt,
   division_near zero_near (capture_near Fixed.Circle.pi_ok) G.cp k.isLt.le,
   division_near zero_near (capture_near Fixed.Circle.pi_ok) G.cp k.isLt⟩

theorem good (j : Fin (G.rows i)) (k : Fin G.cols) : (tile G i j k).Good :=
  ⟨G.row_low _ j.isLt.le,G.row_step _ _,G.row_high _ j.isLt,(G.col_range k.isLt.le).1,
    G.col_step _,(G.col_range k.isLt).2⟩

theorem inside (j : Fin (G.rows i)) (k : Fin G.cols) (s : Fast.Pair) :
    (tile G i j k).within (layer i s) := by
  have a : Latitude (angle i.val) (G.row i j.val) :=
    ⟨(Lattice.latitude i).lo,(G.row_range i j.isLt.le).1,G.row_high i j.isLt.le⟩
  have b : Latitude (G.row i (j.val+1)) (angle (i.val+1)) :=
    ⟨G.row_low i j.isLt,(G.row_range i j.isLt).2,(Lattice.latitude i).hi⟩
  have ⟨l,m,r⟩ := breaks i
  have u : (0:ℝ) ≤ Lattice.z i.val := by exact_mod_cast l
  have v : (Lattice.z i.val:ℝ) ≤ Lattice.z (i.val+1) := by exact_mod_cast m.le
  have w : (Lattice.z (i.val+1):ℝ) ≤ 1 := by exact_mod_cast r
  have q := And.intro a.mono b.mono
  rw [angle,angle,sin_arcsin (by linarith only [u]) (v.trans w),
    sin_arcsin (by linarith only [u,v]) w] at q
  exact q

def panels := ⋃ i, ⋃ j, ⋃ k, (tile G i j k).region

theorem cover : (Set.univ : Set Frame) ≤ᵐ[uniform] panels G := by
  filter_upwards [height_pos,height_lt,longitude_pos] with R h₀ h₁ h₂
  obtain ⟨u,⟨_,e⟩,_⟩ := G.partition (Hats.height R) (longitude R) ⟨h₀,h₁⟩
    ⟨h₂,(longitude_range _).2⟩ (true,true)
  exact fun _ => Set.mem_iUnion.mpr ⟨u.2.1.1,Set.mem_iUnion.mpr ⟨u.2.1.2,
    Set.mem_iUnion.mpr ⟨u.2.2,e⟩⟩⟩

end Quilt

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
