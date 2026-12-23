import N18.Radial.ChartFastInputs

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


structure Test where
  t : ℕ
  proof : Option Ticket

variable {r : Fin 13 → ℕ} {k : ℕ} (D : Board r k) (I : Input)
    (M : Market) (s l q c : ℕ) (top : Bool)

def accepts (p : Test) :=
  match p.proof with
  | none => false
  | some T => checkBid D I M s l q c p.t top T

variable (G : Batch.Engine) (B : Series.Block)

def runTests (ps : List Test) :=
  let D := fresh (Lattice.design s)
  let I := fixedInput G B s
  let M := formMarket (G.A c)
  ps.all (accepts D I M s l q c top)

def ForTilts (ts : List ℕ) :=
  ∀ t ∈ ts, condition s l q c t top G B

theorem runTests_ok (ps : List Test) (h : runTests s l q c top G B ps = true) :
    ForTilts s l q c top G B (ps.map Test.t) := by
  intro t ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  simp only [runTests,fresh_ok,input_ok] at h
  have a := List.all_eq_true.mp h p hp
  unfold accepts at a
  split at a
  · contradiction
  · exact atKey_ok _ _ _ _ _ _ _ _ _ a

theorem withTilts (ts : List ℕ) (ps : List Test) (e : ps.map Test.t = ts)
    (h : runTests s l q c top G B ps = true) : ForTilts s l q c top G B ts := by
  rw [← e]
  exact runTests_ok _ _ _ _ _ _ _ _ h

theorem ForTilts.append {u v : List ℕ} (hu : ForTilts s l q c top G B u)
    (hv : ForTilts s l q c top G B v) : ForTilts s l q c top G B (u++v) := by
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · exact hu t h
  · exact hv t h

end N18.Radial.Fast
