import N18.Radial.ChartMidRack
import N18.Radial.ChartMidShopFieldProof

namespace N18.Radial.Fast.ShortProduct.Rack

set_option maxHeartbeats 1000000

theorem regular {u v : Int64} (a : Small u) (b : Small v) (h : u.toInt ≤ v.toInt) :
    Bolt.nearby ⟨u,v,none⟩ = true := by
  rw [Small,abs_le] at a b
  simp only [Bolt.nearby,Option.isNone_none,Bool.and_eq_true,decide_eq_true_eq,Int64.le_iff_toInt_le]
  exact ⟨⟨⟨trivial,a.1⟩,h⟩,b.2⟩

theorem hull_ok {x y : Word} (hx : Bolt.nearby x = true) (hy : Bolt.nearby y = true) :
    Bolt.nearby (x.hull y) = true := by
  obtain ⟨_,a,b,u⟩ := near_bounds ((Bolt.nearby_eq x).symm.trans hx)
  obtain ⟨_,c,d,v⟩ := near_bounds ((Bolt.nearby_eq y).symm.trans hy)
  simp only [Bolt.nearby,Bool.and_eq_true] at hx hy
  rw [Word.hull,if_pos (Bool.and_eq_true_iff.mpr ⟨hx.1.1.1,hy.1.1.1⟩)]
  apply regular
  · rw [Small,abs_le] at a c ⊢
    rw [Word.i64_min]
    omega
  · rw [Small,abs_le] at b d ⊢
    rw [Word.i64_max]
    omega
  · rw [Word.i64_min,Word.i64_max]
    omega

theorem opp_ok {x : Word} (h : Bolt.nearby x = true) :
    x.opp = Word.mk (-x.hi) (-x.lo) none ∧ Bolt.nearby x.opp = true := by
  obtain ⟨_,a,b,u⟩ := near_bounds ((Bolt.nearby_eq x).symm.trans h)
  simp only [Bolt.nearby,Bool.and_eq_true] at h
  rw [Word.opp,if_pos (by simp [Word.usable,h.1.1.1,small_light a,small_light b])]
  refine ⟨rfl,regular (small_neg b) (small_neg a) ?_⟩
  rw [(light_neg (small_light b)).1,(light_neg (small_light a)).1]
  omega

theorem box_eq (s : Bool) (t : Table) (x y : Word) (hx : Bolt.nearby x = true)
    (hy : Bolt.nearby y = true) :
    box (low s t x) (high s t x) (low s t y) (high s t y) = Banks.joined s t x y ∧
      Bolt.nearby (Banks.joined s t x y) = true := by
  have p := hull_ok hx hy
  obtain ⟨e,f⟩ := opp_ok p
  obtain ⟨_,a,b,_⟩ := near_bounds ((Bolt.nearby_eq x).symm.trans hx)
  obtain ⟨_,c,d,_⟩ := near_bounds ((Bolt.nearby_eq y).symm.trans hy)
  obtain ⟨_,g,h,_⟩ := near_bounds ((Bolt.nearby_eq _).symm.trans p)
  simp only [Bolt.nearby,Bool.and_eq_true] at hx hy
  have k : x.hull y = ⟨min x.lo y.lo,max x.hi y.hi,none⟩ := by
    rw [Word.hull,if_pos (Bool.and_eq_true_iff.mpr ⟨hx.1.1.1,hy.1.1.1⟩)]
  simp only [low,high,Banks.joined]
  split
  · refine ⟨?_,f⟩
    rw [e,box]
    congr 1
    · apply Int64.toInt_inj.mp
      rw [Word.i64_min,(light_neg (small_light h)).1,(light_neg (small_light b)).1,
        (light_neg (small_light d)).1,k]
      simp only [Word.i64_max]
      omega
    · apply Int64.toInt_inj.mp
      rw [Word.i64_max,(light_neg (small_light g)).1,(light_neg (small_light a)).1,
        (light_neg (small_light c)).1,k]
      simp only [Word.i64_min]
      omega
  · exact ⟨k.symm,p⟩

theorem mix_eq (l : Lookup) (x y : Word) (a : good l = true)
    (b : Bolt.nearby x = true) (c : Bolt.nearby y = true) :
    mix l x y = Ramp.blend l x y := by
  simp only [good,Bool.and_eq_true] at a
  rw [Ramp.blend_eq,← Blend.blend_eq,Blend.blend,if_pos]
  · rfl
  · simp [Blend.narrow,b,c,a]

end N18.Radial.Fast.ShortProduct.Rack
