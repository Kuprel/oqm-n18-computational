import N18.Radial.ChartFirstPosting
import N18.Radial.ChartLatitudeTierProof

namespace N18.Radial.Fast.Refine.Latitude.Posting

open N18.Interpolation.LabelLaw.Ball.Chart.First

variable {r : Fin 13 → ℕ} {c n : ℕ}

theorem product_eq {m v : ℤ} (hm : PackedCost.fits m = true)
    (hv : PackedCost.fits v = true) :
    product (Limb.word m) (Limb.word v) = prodUp m v := by
  rw [← PackedCost.times_eq]
  simp only [PackedCost.times,PackedCost.term,hm,hv,Bool.and_self,if_true,product,PriceRows.rem]

theorem scatter_eq (P : Sheet n) (k : Fin n) (j : Fin 22) (v : Slot → ℤ)
    {m : ℤ} (hm : PackedCost.fits m = true) (hv : (PriceRows.row v).valid = true) :
    scatter P k j (PriceRows.row v) (Limb.word m) = Dense.scatter P k j v m := by
  simp only [PriceRows.row,PriceRows.pack,PriceRows.allowed,Bool.and_eq_true] at hv
  obtain ⟨⟨a,b,c⟩,d,e,f⟩ := hv
  simp only [scatter,PriceRows.row,PriceRows.pack,Dense.scatter,
    product_eq hm a,product_eq hm b,product_eq hm c,
    product_eq hm d,product_eq hm e,product_eq hm f]

theorem deposit_eq (P : Sheet n) (k : Fin n) (w : Weights) :
    deposit P k w (PriceRows.row w.low) (PriceRows.row w.high) =
      Dense.deposit P k w w.weight := by
  unfold deposit
  split
  · next e => rw [Dense.deposit,if_pos e]
  split
  · next h =>
    simp only [Bool.and_eq_true] at h
    rw [Dense.deposit,if_neg (by assumption)]
    simp only [scatter_eq _ _ _ _ h.2 h.1.1,
      scatter_eq _ _ _ _ h.2 h.1.2]
  · rfl

theorem post_eq (v : PriceRows.Table (n+1)) : post v = Latitude.post v := by
  funext B w m
  have z (P : Sheet (n+1)) (k : Fin (n+1)) : Dense.deposit P k w 0 = P := by
    rw [Dense.deposit,if_pos rfl]
  simp only [post,Latitude.post,tier,Latitude.tier,deposit_eq,Dense.push,sub_self,z]

theorem runs_eq (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth : ℕ)
    (v : Sheet (n+1)) (R : Reserve) (M : Market) :
    runs (r:=r) (c:=c) D dy X H depth v R M = Latitude.runs (r:=r) (c:=c) D dy X H depth v R M := by
  simp only [runs,Latitude.runs,post_eq]

end N18.Radial.Fast.Refine.Latitude.Posting
