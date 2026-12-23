import N18.Radial.ChartMidMeridianFirthRegion

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint.Signed
open Pole Minted Lantern



variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}

def pair (w : Lantern.Tariff) : Lantern.Tariff :=
  fun i => w (i.1,true,i.2.2) + w (i.1,false,i.2.2)

def rebate (ws : List Lantern.Tariff) (r : ℚ) : Lantern.Tariff :=
  fun i => global ws i + (r/2) * (global (ws.map pair) i - pair (global ws) i)

variable {ws : List Lantern.Tariff}

theorem zero (off : ∀ v ∈ ws, ∀ i, Tiny.partner i → v i = 0) (a : ℚ)
    (i : Axis) (h : Tiny.partner i) : rebate ws a i = 0 := by
  have hp : ∀ v ∈ ws.map pair, ∀ j, Tiny.partner j → v j = 0 := by
    intro v hv j hj
    obtain ⟨v,h₀,rfl⟩ := List.mem_map.mp hv
    rw [pair,off v h₀ (j.1,true,j.2.2) hj,off v h₀ (j.1,false,j.2.2) hj,add_zero]
  rw [rebate,Lantern.zero off i h,Lantern.zero hp i h,pair,Lantern.zero off (i.1,true,i.2.2) h,
    Lantern.zero off (i.1,false,i.2.2) h,add_zero,sub_zero,mul_zero,add_zero]

theorem total (ws : List Lantern.Tariff) (k : Fin 22) (j : Fin 3) :
    global (ws.map pair) (k,true,j) = global (ws.map pair) (k,false,j) := by
  induction ws with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,global,List.foldr_cons,global,List.foldr_cons]
    exact congrArg (max (pair v (k,true,j))) ih

theorem sign_le (hw : w ∈ ws) {a : ℚ} {x : ℝ}
    (ha : 0 ≤ a) (hl : (a:ℝ) ≤ 1+x) (hu : (a:ℝ) ≤ 1-x) (k : Fin 22) (j : Fin 3) :
    (1+x)*(w (k,true,j):ℝ)+(1-x)*(w (k,false,j):ℝ) ≤
      (1+x)*(rebate ws a (k,true,j):ℝ)+(1-x)*(rebate ws a (k,false,j):ℝ) := by
  have h₁ := Rat.cast_le (K:=ℝ) |>.mpr (Lantern.upper hw (k,true,j))
  have h₂ := Rat.cast_le (K:=ℝ) |>.mpr (Lantern.upper hw (k,false,j))
  have h₃ := Rat.cast_le (K:=ℝ) |>.mpr
    (Lantern.upper (List.mem_map_of_mem (f:=pair) hw) (k,false,j))
  simp only [rebate,total,pair,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,
    Rat.cast_ofNat] at h₃ ⊢
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h₁),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h₂),
    mul_nonneg (Rat.cast_nonneg.mpr ha : (0:ℝ) ≤ a) (sub_nonneg.mpr h₃)]

end Grid.Joint.Signed
end LatitudeBand
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
