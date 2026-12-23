import N18.Radial.ChartFirstAnisoCover

namespace N18.Radial.Fast.Refine.Latitude.Basal

variable {r : Fin 13 → Nat} {c n : Nat}

def reset (s : Spot) : Spot :=
  { s with data := { s.data with high := fun _ => 0 } }

def correct (q : Quad) : Quad :=
  save4 fun a => if a.1 then at4 q a else reset (at4 q a)

/-- At zero latitude the rising northern hat vanishes in every longitude slot. -/
def quad (Z : Test r c) (x : Cell r c) :=
  let q := Z.quad x
  if x.2.1.1.val = 0 ∧ x.2.1.2.val = 0 ∧ x.1 = (true,true) then correct q else q

def step (Z : Test r c) (H : Cache 13 Word) (pay : ByRule.Rule n)
    (B : Book n) (x : Cell r c) :=
  let W := Z.spacing x
  Eager.cover pay Z.depth W (Test.guarantee H x W) (quad Z x) B

def collect (Z : Test r c) (H : Cache 13 Word) (pay : ByRule.Rule n) :=
  walk (step Z H pay) (Book.empty n)

def initial (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth : Nat) : Book 1 :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  collect Z H (assign (fun _ _ => 0))

end N18.Radial.Fast.Refine.Latitude.Basal
