import N18.Radial.ChartFirstInlandShared

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Endpoint
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta

open Tiny.Arch.Fleet TinyNative.Delta.Quick
open Tiny.Cap.FastCheck (actual)

def pin (U : Cells) (w r : Values) :=
  TinyNative.Cap.allowed Native.table U && schurTest U w (perron U w r) r

def pair (L R : Cells) (w : Values) (bs : List TinyNative.Delta.Block) :=
  let r := charges bs w
  pin L w r && pin R w r

def test (x : Desk) (L R : Cells) (n m : ℕ) (z : Values) :=
  let ts := precompute x
  let p := chargeFor x ts
  let bs := stockFor x p ts
  let ys := (retainedClips x n bs).map Clip.decode
  let w := refineWeights x.kernel ys m z
  x.allowed && checkCharge p && bs.all Clip.ok && pair L R w ys

set_option maxHeartbeats 1600000

theorem verify {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {P : Route}
    {U V L R : Cells} {n m : ℕ} {z : Values}
    (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hn : ∀ i j, 0 ≤ actual V i j) (hm : Measurable Q.f)
    (hv : V = L ∨ V = R) (leK : ∀ i j, actual V i j ≤ actual U i j)
    (hc : test (boardDesk U g r P) L R n m z = true) :
    (∀ i j, actual V i j = actual V j i) ∧
    ∀ A, Obstruction (actual V) Q.f A → False := by
  let p := paidOut U g P
  let bs := retained Native.table r g p (corridors P)
  let xs := bs.map Quick.pack
  let ys := (Quick.runPeel Pole.tariff U n (seed Wing.capacity) xs).map Clip.decode
  let w := refineWeights U ys m z
  rw [test,precompute_eq] at hc
  change (TinyNative.Cap.allowed Native.table U && checkCharge p &&
    xs.all Clip.ok && pair L R w ys) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := hc
  obtain ⟨ms,mu,_⟩ := Cap.FastCheck.allowed_ok a
  have hx : pin V w (charges ys w) = true := by
    obtain ⟨l,r⟩ := (Bool.and_eq_true ..).mp e
    rcases hv with rfl|rfl
    · exact l
    · exact r
  obtain ⟨allow,g'⟩ := (Bool.and_eq_true ..).mp hx
  obtain ⟨hs,hu,hb⟩ := Cap.FastCheck.allowed_ok allow
  obtain ⟨hp,ha⟩ := charge_ok b
  obtain ⟨vv,vx,he⟩ := packed c
  have hf : Tiny.Pole.Fits U (actual U) := fun _ _ => rfl
  have vf : Tiny.Pole.Fits V (actual V) := fun _ _ => rfl
  have mn (i j : Axis) := (hn i j).trans (leK i j)
  refine ⟨hs,?_⟩
  intro A hA
  have h' := shared h ok mu hs hn hb hf ms mn leK hA
  have h'' := enlarge leK h'
  have cov : Covered (due Q p) (A \ omitted Q.T g P) (xs.map Clip.decode) := by
    unfold xs
    rw [he]
    exact retained_covered h k ok hp ha vv hA.meas
  have pass : TinyNative.Delta.complete V w (perron V w (charges ys w)) ys = true := g'
  exact (sparse cov vx h'' mu ms hf (seed_ok h'') n).final pass h' hu hn hs vf
    (due_meas hm _) (due_int ..)

end Chart.First.Inland.Endpoint
end
end N18.Interpolation.LabelLaw.Ball
