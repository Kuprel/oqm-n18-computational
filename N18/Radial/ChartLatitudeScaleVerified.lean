import N18.Radial.ChartLatitudeScaleQuick
import N18.Radial.ChartLatitudeScaleCover
import N18.Radial.ChartTinyArchCache

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch.Vary
open Pole N18.Radial.TinyNative.Delta

open Fleet TinyNative.Delta.Quick

open Cap.FastCheck (actual)

theorem verified {q : ℚ} {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {P : Route}
    {U : Cells} {n m : ℕ} {z : Values}
    (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hn : ∀ i j, 0 ≤ actual U i j) (hm : Measurable Q.f)
    (hq : 0 < q) (hc₀ : Q.T.c ≤ q)
    (hc : TinyNative.Delta.Vary.process q (boardDesk U g r P) n m z = true) :
    (∀ i j, actual U i j = actual U j i) ∧
    ∀ A, Obstruction (actual U) Q.f A → False := by
  let p := assessment q U g P
  let bs := ledger q r g p P
  let xs := bs.map Quick.pack
  rw [TinyNative.Delta.Vary.process,precompute_eq] at hc
  have eqL : (boardDesk U g r P).lanes = corridors P := rfl
  rw [eqL,corridors_eq] at hc
  have hpart := fun (f : Parcel → Block) => (List.map_map (l:=plots P) (f:=parcel) (g:=f))
  simp only [hpart,Function.comp_def] at hc
  have hen : ((plots P).map parcel).all (fun y =>
      TinyNative.Delta.Vary.enough Native.table r g p y.b y.l y.u) = ready r g p P := by
    rw [List.all_map]
    rfl
  change (TinyNative.Cap.allowed Native.table U && checkCharge p &&
    (((plots P).map parcel).all (fun y =>
      TinyNative.Delta.Vary.enough Native.table r g p y.b y.l y.u)) &&
    xs.all Clip.ok && optimize U ((Quick.runPeel Pole.tariff U n
      (seed Wing.capacity) xs).map Clip.decode) m z) = true at hc
  rw [hen] at hc
  change (TinyNative.Cap.allowed Native.table U && checkCharge p && ready r g p P &&
    xs.all Clip.ok && optimize U ((Quick.runPeel Pole.tariff U n
      (seed Wing.capacity) xs).map Clip.decode) m z) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨a,b⟩,ho⟩,c⟩,e⟩ := hc
  obtain ⟨hs,hu,hb⟩ := Cap.FastCheck.allowed_ok a
  obtain ⟨w,v,g'⟩ := optimize_ok e
  obtain ⟨hp,ha⟩ := charge_ok b
  obtain ⟨hv,hx,he⟩ := packed c
  have hf : Fits U (actual U) := fun _ _ => rfl
  refine ⟨hs,?_⟩
  intro A hA
  have h' := precharge (m:=q) h ok hu hs hn hb hf hA
  have z : Covered (Q.residual (vector p)) (A \ removed Q.T q g P) (xs.map Clip.decode) := by
    unfold xs
    rw [he]
    exact finish_all h k ok hp ha hq hc₀ ho hv hA.meas
  exact (Fleet.sparse z hx h' hu hs hf (seed_ok h') n).final g' h' hu hn hs hf
    (debit_meas hm _ _) (Q.residual_int _)


end Arch.Vary

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
