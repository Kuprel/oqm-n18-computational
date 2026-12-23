import N18.Radial.ChartTinyArchNarrowCheck

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Tide.Marker
open Quick Fleet
open Ribbon (Fan)
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

/-- A proposed slope. Both guard tests in the verifier still inspect all active panels. -/
@[noinline] def suggest (d : Desk) (rs : List Spray.Layer) (bs : List Clip) : ℚ :=
  let v := Lee.cap d bs
  let limit := rs.foldl (fun a row =>
    if Cloud.fixed a row.site || (sift row.blocks v).isEmpty then a else
      let x := rat (Vane.longitude row.site.P).b
      let h := rat row.site.P.z.b
      min a (max 0 (-x/(h-1/50)))) (4:ℚ)
  ((1000*limit).floor : ℚ)/1000

theorem stock_view (s : ℚ) (xs : List Spray.Layer) :
    Cloud.stock (Spray.view s xs) = Cloud.stock (Spray.view 0 xs) := by
  simp only [Cloud.stock,Spray.view,List.flatMap_map]

variable (fan : Fan) (h : Narrow.Arcs) (bundle : PairedRates.Bundle)
    (f : Range) (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values)
    (j m r n : ℕ) (qs : List Prism.Profile)


def verify (T : Values) (s q : ℚ) :=
  let d := x.desk
  let cache := Narrow.board fan h d
  let p := (Dock.matched x f cache L R).funded T
  let layers := Loft.layers bundle d p cache
  let bs := Cloud.stock (Spray.view 0 layers)
  let zs := (Scout.scout d j bs 13 10000).stock
  let V := (Spray.aim x s).read
  let c := {d with kernel := V}
  let zz := (Scout.scout c m zs 13 20000).stock
  let U := (Spray.aim x q).read
  let u := {d with kernel := U}
  let es := (Scout.scout u r zz 13 150000).stock
  let ys := Sail.trim (Upfront.late T) (es.map Clip.decode)
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    c.allowed && u.allowed && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) &&
    p.check && bs.all Clip.ok && Cloud.tested d (Spray.view s layers) zs &&
    Cloud.tested c (Spray.view q layers) zz &&
    checkBlocks ys && qs.any (GustCheck.single U U d.t a ys n)

theorem verify_eq (s q : ℚ) :
    Narrow.fast fan h bundle ⟨s,q,m,r⟩ f x L R a j n qs =
      verify fan h bundle f x L R a j m r n qs (contract (Spray.aim x q).read a) s q := by
  simp only [verify,Narrow.fast,stock_view s]

def dynamic :=
  let d := x.desk
  let cache := Narrow.board fan h d
  let T := contract d.kernel a
  let p := (Dock.matched x f cache L R).funded T
  let layers := Loft.layers bundle d p cache
  let bs := Cloud.stock (Spray.view 0 layers)
  let zs := (Scout.scout d j bs 13 10000).stock
  let s := suggest d layers zs
  let V := (Spray.aim x s).read
  let c := {d with kernel := V}
  let zz := (Scout.scout c m zs 13 20000).stock
  let q := suggest c layers zz
  let U := (Spray.aim x q).read
  let u := {d with kernel := U}
  let es := (Scout.scout u r zz 13 150000).stock
  let ys := Sail.trim (Upfront.late T) (es.map Clip.decode)
  decide (contract U a = T) &&
    (decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
      c.allowed && u.allowed && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) &&
      p.check && bs.all Clip.ok && Cloud.tested d (Spray.view s layers) zs &&
      Cloud.tested c (Spray.view q layers) zz &&
      checkBlocks ys && qs.any (GustCheck.single U U d.t a ys n))

theorem sound (pass : dynamic fan h bundle f x L R a j m r n qs = true) :
    ∃ v : SprayCheck.Plan, Narrow.fast fan h bundle v f x L R a j n qs = true := by
  let d := x.desk
  let cache := Narrow.board fan h d
  let T := contract d.kernel a
  let p := (Dock.matched x f cache L R).funded T
  let layers := Loft.layers bundle d p cache
  let bs := Cloud.stock (Spray.view 0 layers)
  let zs := (Scout.scout d j bs 13 10000).stock
  let s := suggest d layers zs
  let V := (Spray.aim x s).read
  let c := {d with kernel := V}
  let zz := (Scout.scout c m zs 13 20000).stock
  let q := suggest c layers zz

  have good : (decide (contract (Spray.aim x q).read a = T) &&
      verify fan h bundle f x L R a j m r n qs T s q) = true := pass
  obtain ⟨he,hv⟩ := (Bool.and_eq_true ..).mp good
  have eq : contract (Spray.aim x q).read a = T := of_decide_eq_true he
  refine ⟨⟨s,q,m,r⟩,?_⟩
  rw [verify_eq, eq]
  exact hv

end Tide.Marker

end Arch

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
