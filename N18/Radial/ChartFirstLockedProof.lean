import N18.Radial.ChartFirstLockedAxes

namespace N18.Radial.Fast.Refine.Locked

variable {F : Frame}

theorem hess_eq (h : locked F = true) (y p x : Word) (B : Triple Partials)
    (P : Partials) (i : Pair) :
    (F.refresh y p x).hess B P i i =
      bend (extract (F.refresh y p x) i) P.x P.xx B.lat.v B.lat.x := by
  have r := still h i
  have a : (F.refresh y p x).dc i = Word.zero := r.dc
  have b : (F.refresh y p x).dw i = Word.zero := r.dw
  have c : (F.refresh y p x).du i = Word.zero := r.du
  have d : (F.refresh y p x).ddw i i = Word.zero := r.ddw
  have e : (F.refresh y p x).ddu i i = Word.zero := r.ddu
  simp only [Geometry.hess,Geometry.extra,Geometry.rate,Geometry.slope,bend,extract,
    a,b,c,d,e,FixedTilt.times_zero,zero_prod,add_zero_zero]

theorem estimate_eq (h : locked F = true) (y p x : Word) (l : Lookup) (q : Edges.Request)
    (t : Triple Library) (s : Triple Edges.Shelf) (i : Pair) :
    (estimate F (axes F y p x) l q t s).h i i =
      (Edges.bound (F.refresh y p x) t s l q).h i i := by
  simp only [estimate,save2_ok,Edges.bound,hess_eq h,axes_ok h]
  split
  · rfl
  · simp only [bend,blank,FixedTilt.times_zero,add_zero_zero]

theorem loss_eq (A : Anchor) (W : Sizes) (g : Pair) (a : Bool) (v : Word)
    (E T : Enclosure) (h : ∀ i, E.h i i = T.h i i) :
    noLoss A W g a ⟨v,E⟩ = noLoss A W g a ⟨v,T⟩ := by
  rcases g with ⟨b,_|_⟩ <;>
    simp only [noLoss,Enclosure.signed,Enclosure.fine,Enclosure.upper,sum4,
      if_true,Bool.false_eq_true,if_false,h]

theorem column_eq (F : Frame) (A : Anchor) (W : Sizes) (g : Pair) (a : Bool)
    (r y p : Word) (t : Triple Library) (s : Triple Edges.Shelf) :
    noLoss A W g a (column F (locked F) A r y p t s) =
      let M := F.probe A r y p
      noLoss A W g a ⟨M.value t A.z,
        Edges.bound M.g t s M.nearVertex (Edges.request M.nearVertex.route)⟩ := by
  simp only [column,Frame.probe,Sample.value]
  split
  · rename_i h
    exact loss_eq A W g a _ _ _ (estimate_eq h y p _ _ _ t s)
  · rfl

theorem vertex_eq (U : RowFrame) (J : Edges.Store) (y : Word) :
    vertex U J (flags U) y y.normal = signedAt noLoss U J y := by
  simp only [vertex,signedAt,flags,RowFrame.samples,save2_ok,column_eq]

variable {n k : ℕ} {r : Fin 13 → ℕ}

theorem field_eq (D : Board r k) (I : Input) (c t : Word) (J : Edges.Store) :
    field D I c t J = signedData noLoss D I c t J := by
  simp only [field,signedData,cache_ok,vertex_eq]

theorem atPoint_eq (dual : Bool) (D : Board (fun i => r i+1) (k+1))
    (U : Reserve) (dy : Cache 13 Word) (I : Input) (J : Edges.Store) (M : Market) (W : Sheet 1)
    (c t : Word) (P : Sheet (n+1)) (extra : Bool) (depth q : ℕ)
    (gamma : Word) (f : ℤ → Bool) :
    atPoint dual D U dy I J M W c t P extra depth q gamma f =
      PackedCost.atPoint dual D U dy I J M W c t P extra depth q gamma f := by
  rw [atPoint,PackedCost.atPoint,field_eq,FixedTilt.field_eq]

end N18.Radial.Fast.Refine.Locked
