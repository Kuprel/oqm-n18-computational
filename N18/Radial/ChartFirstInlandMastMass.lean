import N18.Radial.ChartFirstInlandMastCost

namespace N18.Radial.TinyNative.Delta.Quick.Mast
open N18.Radial.Fast N18.Radial.Fast.ShortProduct
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (rat_strict)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

theorem second_eq (r : Factor) (A : Arc) (k e : Word) (q : ℚ) :
    second r A k e q =
      up (Glint.weight r q 1 * amount (Glint.source r q 1) A k e (Glint.index r 1)) := by
  by_cases h : r.use
  · simp [second,h,Glint.weight,Glint.special,Glint.source,Glint.index,cap_eq,top_eq]
  simp [second,h,Glint.weight,Glint.special,Glint.source,Glint.index,← top_eq,plain]

def part (r : Factor) (A : Arc) (k e : Word) (q : ℚ) (j : Fin 3) :=
  min (amount (squeeze r) A k e j)
    (rat (up (Glint.weight r q j *
      amount (Glint.source r q j) A k e (Glint.index r j))))

theorem part_eq (r : Factor) (A : Arc) (k e : Word) (q : ℚ) (j : Fin 3) :
    (mass r A k e q).get j = part r A k e q j := by
  fin_cases j
  · change rat (top (squeeze r) A k e 0) = part r A k e q 0
    simp [part,Glint.weight,Glint.special,Glint.source,Glint.index,← top_eq,top_zero,plain]
  · change rat (min (top (squeeze r) A k e 1) (second r A k e q)) = part r A k e q 1
    rw [part,rat_strict.monotone.map_min,top_eq,second_eq]
  change rat (if Word.unit < r.lo then min (top (squeeze r) A k e 2) (top r A k e 2)
      else top (squeeze r) A k e 2) = part r A k e q 2
  rw [third,rat_strict.monotone.map_min]
  simp [part,Glint.weight,Glint.special,Glint.source,Glint.index,← top_eq,plain]

def sharper (g : Base) (b : BandData) (l u : ℚ) (P : Position) (e : Envelope) : Envelope :=
  let m := Glint.amounts (Glint.ratios P.f P.z) (Glint.tune e.weights) b.a g.ik (u-l)
  { e with mass := Vector.ofFn fun j => min (e.mass.get j) (rat (up (m.get j))) }

theorem component (g : Base) (b : BandData) (l u : ℚ) (P : Position)
    (F : Outline.Family) (j : Fin 3) :
    ((mask F g b l u P).mass.get j) =
      ((sharper g b l u P (Outline.mask F g b l u P)).mass.get j) := by
  simp only [mask,Outline.mask,sharper,Outline.amounts,Glint.amounts,get_ofFn,
    part_eq,part,squeeze_eq,amount]

theorem mask_eq (g : Base) (b : BandData) (l u : ℚ) (P : Position)
    (F : Outline.Family) :
    mask F g b l u P = sharper g b l u P (Outline.mask F g b l u P) := by
  have h : (mask F g b l u P).mass =
      (sharper g b l u P (Outline.mask F g b l u P)).mass := by
    apply Vector.ext
    intro j hj
    exact component g b l u P F ⟨j,hj⟩
  simp only [mask] at h ⊢
  rw [h]
  rfl

end N18.Radial.TinyNative.Delta.Quick.Mast
