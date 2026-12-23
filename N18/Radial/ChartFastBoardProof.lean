import N18.Radial.ChartFastBoard
import N18.Radial.ChartFastPart

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


variable {n : ℕ}

@[simp] theorem cache_ok {A : Type} (f : Fin n → A) (i : Fin n) : (cache f).get i = f i := by
  simp [Cache.get,cache]

@[simp] theorem keep_ok {T : Fin n → Type} (f : (i : Fin n) → T i) (i : Fin n) :
    (keep f).get i = f i := by
  let get (p : (j : Fin n) × T j) := if h : p.fst = i then h ▸ p.snd else f i
  refine (congrArg get (cache_ok (fun j => (⟨j, f j⟩ : (u : Fin n) × T u)) i)).trans ?_
  simp [get]

@[simp] theorem keep6_ok (f : Slot → ℤ) : from6 (keep6 f) = f := by
  funext i
  simp only [from6,keep6,save2_ok,cache_ok]

def guide : Guide :=
  ⟨cache (fun i => (Fixed.den i).b), cache (fun i => if i.val = 0 then Fixed.unit else 0)⟩

theorem site_ok (z : Latitude) (y : Direction) (g : Pair) :
    Realizes (guide.site z y g) (makeWeights z y g) := by
  have u : (fun a : Axis => guide.price.get a.1) = Pay.dWord := by
    funext a
    simp only [guide,cache_ok, Pay.dWord]
  have v : (fun a : Axis => guide.corner.get a.1) = Pay.zWord := by
    funext a
    simp only [guide,cache_ok,Pay.zWord]
  rw [Guide.site,u,v]
  exact realize_site _

variable (L : Lattice.Layout)

def numRows (i : Fin 13) := L.rows i + 1
def numCols := L.cols + 1

def direction (k : Fin (numCols L)) : Direction :=
  let y := L.bearing k.val
  let t := L.horizontal
  ⟨Word.encode y,keep6 (fun s => (Fixed.Interval.angular y t s).b),L.divisor k⟩

def group (i : Fin 13) (z : Fixed.Interval) (g : Pair) : Strip :=
  ⟨Lattice.startId g.1 g.2 i,Lattice.nextId g.1 g.2 i,
    Lattice.leftSize g.1 g.2 i z,Lattice.rightSize g.1 g.2 i z (L.vertical i),
    Word.encode (if g = (true,true) then Fixed.nominal z else Fixed.Interval.block 0)⟩

def latitude (i : Fin 13) (j : Fin (numRows L i)) : Latitude :=
  let v := L.heights i j.val
  ⟨Word.encode v.1,Word.encode v.2,(L.totalHeight i j).b, save4 (group L i v.1)⟩

def board : Board (numRows L) (numCols L) := prepare guide (latitude L) (direction L)

variable (i : Fin 13) (j : Fin (numRows L i)) (k : Fin (numCols L)) (g : Pair)

def point : L.Sites := (g,⟨i,j⟩,k)

theorem board_x : (board L).x.get k = Word.encode (L.bearing k.val) := by
  simp only [board,prepare,cache_ok,direction]

theorem board_lat :
    ((board L).table.get i).get j = assemble guide (latitude L i j) (cache (direction L)) := by
  simp only [board,prepare,keep_ok,cache_ok]

theorem board_site :
    at4 ((((board L).table.get i).get j).sites.get k) g =
      guide.site (latitude L i j) (direction L k) g := by
  simp only [board_lat,assemble,cache_ok,save4_ok]

theorem weights_atom (m : L.Sites → ℤ) :
    (makeWeights (latitude L i j) (direction L k) g).atom (m (point L i j k g)) =
    Batch.make L m (point L i j k g) := by
  simp only [makeWeights,latitude,direction,save4_ok,Weights.atom,keep6_ok,group,Word.encode_ok]
  rfl

end N18.Radial.Fast
