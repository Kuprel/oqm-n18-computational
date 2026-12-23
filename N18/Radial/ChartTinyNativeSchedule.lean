import N18.Radial.ChartTinyNativeSweep

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole.Native

def pass (q : Pass) : TinyNative.Pass := ⟨tile q.e,q.a,q.b⟩
theorem mass_eq (q : Pass) (i : KeyId) : (pass q).mass i = q.mass i := rfl
theorem fee_eq (q : Pass) (i : KeyId) : (pass q).fee i = q.fee i := rfl
theorem down_eq (x : ℚ) : TinyNative.down x = down x := rfl

theorem check_eq (q : Pass) (p : Vector) : (pass q).check p = q.check p := by
  simp only [TinyNative.Pass.check,Pass.check,pass,tile,dot_eq]

theorem inspect_eq (p : Vector) (i : KeyId) (r q m b : ℚ) (js : List Pass) :
    TinyNative.inspect p i r q m b (js.map pass) = inspect p i r q m b js := by
  induction js generalizing q m b with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,TinyNative.inspect,inspect,check_eq,mass_eq,fee_eq,ih]
    rfl

theorem head_eq (js : List Pass) :
    ((js.map pass).head?.map TinyNative.Pass.a) = js.head?.map Pass.a := by
  cases js <;> rfl

theorem arrange_eq (p : Vector) (es : List Edge) :
    TinyNative.arrange p (es.map tile) = (arrange p es).map pass := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,TinyNative.arrange,arrange,ih,head_eq]
    simp only [List.map_cons,pass,tile,down_eq,dot_eq]

theorem plan_eq (p : Vector) (es : List Edge) (i : KeyId) :
    TinyNative.plan p (es.map tile) i = (plan p es i).map pass := by
  unfold TinyNative.plan plan
  rw [filter_eq tile _ (fun e => decide (0 < e.cap i)) (fun _ => rfl),arrange_eq]

theorem verify_eq (p r : Vector) (es : List Edge) :
    TinyNative.verify p r (es.map tile) = verify p r es := by
  simp only [TinyNative.verify,verify,plan_eq,inspect_eq]

theorem ask_eq (i : KeyId) (m b : ℚ) (js : List Pass) :
    TinyNative.ask i m b (js.map pass) = ask i m b js := by
  induction js generalizing m b with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,TinyNative.ask,ask,mass_eq,fee_eq,ih]
    rfl

theorem weights_eq (p : Vector) (es : List Edge) :
    (TinyNative.weights p (es.map tile)).val = weights p es := by
  simp only [TinyNative.weights,weights,stash_eq,Pole.cache_eq,plan_eq,ask_eq]

theorem test_eq (U : Cells) (n : ℕ) (p : Vector) (es : List Edge) :
    TinyNative.test tariff U n p (es.map tile) = test U n p es := by
  simp only [TinyNative.test,test,TinyNative.valid,valid,peel_eq,weights_eq,prices_eq,verify_eq]

end Pole.Native

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
