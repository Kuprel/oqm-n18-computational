import N18.Radial.ChartMidSupport

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real MidCalc

namespace Strip

def cornerI (L : Strip) (a c : ℤ) : Words 8 :=
  let f := L.steps.fraction (circular a).sin
  let p := tones (circular c).cos
  (Fast.cache (fun i : Fin 8 => (Specimen.mk f p 0).get i.succ)).get

def jitter := real 100000

theorem cornerI_ok (L : Strip) {a c : ℤ} {x y : ℝ}
    (ha : Near a x 13) (hc : Near c y 13) (hx : x ∈ Icc 0 π) (hy : y ∈ Icc 0 π)
    (i : Fin 8) :
    |corner (L.z (sin x)) y i - Limit.vector (L.cornerI a c) i| ≤ jitter := by
  have p := (circular_ok ha hx (by norm_num)).2
  have q := (circular_ok hc hy (by norm_num)).1
  have lat := L.fraction_near (p.mono (by norm_num))
  obtain ⟨⟨u,v⟩,rfl⟩ := index8.surjective i
  have f : Near (if u=0 then unit-L.steps.fraction (circular a).sin else
      L.steps.fraction (circular a).sin) (L.shape u x) 404 := by
    unfold shape
    split
    · have z : Near unit 1 0 := by simp [Near]
      exact (z.sub lat).mono (by norm_num)
    · exact lat
  have g := tones_near (q.mono (by norm_num)) v
  have t := g.bound (show |tone v y| ≤ 1 from abs_cos_le_one _) (N:=2)
    (by norm_num [tick,unit])
  have s := (f.mul g (L.shape_bound _ _) t).mono (show _ ≤ (100000:ℝ) by norm_num)
  rw [abs_sub_comm]
  simp only [corner,Equiv.symm_apply_apply,shapeAt,Limit.vector,cornerI,Fast.cache_ok,
    specimen_eq,jitter,real,Int.cast_ofNat]
  simpa only [Near,shape,real,tick,mul_one_div] using s

end Strip

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
