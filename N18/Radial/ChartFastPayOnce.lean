import N18.Radial.ChartFastPendingProof

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


variable {r : Fin 13 → ℕ} {k : ℕ} (D : Board r k) (X : Field r k)
    (M : Market) {n : ℕ} (P : Sheet (n+1)) (s l q γ : ℕ)

def payOnce :=
  let Q : Bid n := ⟨P,Word.encode (Pay.ratio γ),true⟩
  let B := Q.collect D X
  let V := B.prices M q
  decide (B.errors = 0) && Pay.fits s l γ (B.due V) && V.passes V

theorem payOnce_eq :
    payOnce D X M P s l q γ =
    payUpper D X M P (M.actual (total D X P P γ true) q) s l q γ := by
  let Q : Bid n := ⟨P,Word.encode (Pay.ratio γ),true⟩
  let B := Q.collect D X
  have key (V : Sheet (n+1)) : B.total V = total D X P V γ true := collect_ok Q rfl V D X
  have matchPrices (V : Sheet (n+1)) : M.actual (total D X P V γ true) q = B.prices M q :=
    (congrArg (fun u => M.actual u q) (key V).symm).trans (pending_prices _ _ V _).symm
  simp only [payUpper,matchPrices]
  rw [← key]
  rfl

end N18.Radial.Fast
