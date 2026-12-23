import N18.Radial.ChartTinyNativeTide

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


namespace FastCheck
open Pole.Native

theorem run_eq (q : ℚ) (js : List Pass) :
    TinyNative.Wing.run q (js.map pass) = run q js := by
  induction js generalizing q with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,TinyNative.Wing.run,run,ih]
    rfl

theorem inspect_eq (i : KeyId) (c r m b : ℚ) (js : List Pass) :
    TinyNative.Wing.inspect i c r m b (js.map pass) = inspect i c r m b js := by
  induction js generalizing m b with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,TinyNative.Wing.inspect,inspect,mass_eq,fee_eq,ih]
    rfl

theorem ask_eq (i : KeyId) (c m b : ℚ) (js : List Pass) :
    TinyNative.Wing.ask i c m b (js.map pass) = ask i c m b js := by
  induction js generalizing m b with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,TinyNative.Wing.ask,ask,mass_eq,fee_eq,ih]
    rfl

theorem arrange_eq (es : List Edge) :
    TinyNative.Wing.arrange (es.map tile) = (arrange es).map pass := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,TinyNative.Wing.arrange,arrange,ih,head_eq]
    rfl

theorem plan_eq (es : List Block) :
    TinyNative.Wing.plan (es.map rawBlock) = (plan es).map pass := by
  rw [TinyNative.Wing.plan,list_edges,arrange_eq]
  rfl

theorem weights_eq (c : Vector) (es : List Block) :
    (TinyNative.Wing.weights c (es.map rawBlock)).val = weights c es := by
  simp only [TinyNative.Wing.weights,weights,stash_eq,Pole.cache_eq,plan_eq,ask_eq]

theorem verify_eq (c : Vector) (es : List Block) :
    TinyNative.Wing.verify c (es.map rawBlock) = verify c es := by
  simp only [TinyNative.Wing.verify,verify,plan_eq,inspect_eq,weights_eq,run_eq]

theorem total_eq (c : Vector) (bs : List Batch) :
    (TinyNative.Wing.total c (raw bs)).val = total c bs := by
  simp only [TinyNative.Wing.total,raw,TinyNative.Cap.lump,List.map_map,Function.comp_def,
    weights_eq,total,Cap.lump,Pole.cache_eq,stash_eq]

theorem amounts_eq (c p : Vector) (bs : List Batch) :
    (TinyNative.Wing.amounts c p (raw bs)).val = amounts c p bs := by
  simp only [TinyNative.Wing.amounts,amounts,total_eq,stash_eq,Pole.cache_eq]

theorem finish_all_eq (U : Cells) (p c : Vector) (bs : List Batch) :
    TinyNative.Wing.finishTest U p c (raw bs) = finish U p c bs := by
  simp only [TinyNative.Wing.finishTest,amounts_eq,Pole.Native.prices_eq,finish]
  simp only [raw,List.all_map,Function.comp_def,verify_eq]

end FastCheck

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
