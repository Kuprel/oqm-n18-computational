import N18.Radial.ChartMidChunk
import N18.Radial.ChartMidRollProof

namespace N18.Radial.Fast.Refine.Latitude.Chunks

theorem plus (a b : UInt64) (h : a ≤ a + b) :
    (a+b).toNat = a.toNat + b.toNat := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add] at h
  rw [UInt64.toNat_add]
  have h₁ := a.toNat_lt
  have h₂ := b.toNat_lt
  omega

theorem get_wide (u : Chunk) (v : PriceRows.Block) (m : UInt64) (i : Fin 6) :
    get (wide u v m) i = get u i + Posting.product m (slot v i) := by
  fin_cases i <;> rfl

theorem get_bump (u : Chunk) (v : PriceRows.Block) (m : UInt64) (i : Fin 6) :
    get (bump u v m) i = get u i + Posting.product m (slot v i) := by
  cases u with
  | big a b c d e f => exact get_wide (.big a b c d e f) _ _ _
  | small a b c d e f =>
    simp only [bump]
    split
    · rename_i h
      obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
      have h₁ := plus _ _ ha
      have h₂ := plus _ _ hb
      have h₃ := plus _ _ hc
      have h₄ := plus _ _ hd
      have h₅ := plus _ _ he
      have h₆ := plus _ _ hf
      have pr : ∀ x, Posting.product m x = ((product m x).toNat : ℤ) := fun _ => rfl
      fin_cases i <;> simp [get,slot,pr,h₁,h₂,h₃,h₄,h₅,h₆]
    · exact get_wide _ _ _ _

variable {n : ℕ}

theorem sheet_eq {P Q : Sheet n} (h : ∀ k j b, Dense.within P k j b = Dense.within Q k j b) :
    P = Q := by
  apply Desk.equal
  apply Array.ext
  · rw [P.size,Q.size]
  · intro i hp hq
    have lt : i < n*132 := hp.trans_eq P.size
    specialize h ⟨i/132,by omega⟩ ⟨i%132/6,by omega⟩ ⟨i%6,by omega⟩
    have h₁ : i/132*132 + (i%132/6*6 + i%6) = i := by omega
    simpa only [Dense.within,h₁] using h

theorem within_expand (p : Grid n) (k : Fin n) (j : Fin 22) (b : Fin 6) :
    Dense.within p.expand k j b = get (p.read k j) b := by
  have h₁ : (k.val * 132 + (j.val * 6 + b.val)) / 6 = k.val * 22 + j.val := by omega
  have h₂ : (k.val * 132 + (j.val * 6 + b.val)) % 6 = b.val := by omega
  simp only [Dense.within,Grid.expand,Array.getElem_ofFn,Grid.read,h₁,h₂]

theorem expand_zero : (Grid.zero n).expand = Sheet.zero n := by
  apply sheet_eq
  intro k j b
  rw [within_expand]
  simp only [Grid.read,Grid.zero,Array.getElem_replicate,Dense.within,Sheet.zero]
  fin_cases b <;> rfl

theorem within_increment (P : Sheet n) (k : Fin n) (j : Fin 22) (b : Fin 6)
    (x : ℤ) (u : Fin n) (l : Fin 22) (i : Fin 6) :
    Dense.within (Dense.increment P k j b x) u l i =
       if k = u ∧ j = l ∧ b = i then Dense.within P u l i + x else Dense.within P u l i := by
  simp only [Dense.within,Dense.increment,Array.getElem_modify]
  split <;> split <;> first | rfl | omega

theorem within_scatter (P : Sheet n) (k : Fin n) (j : Fin 22) (v : PriceRows.Block)
    (m : UInt64) (u : Fin n) (l : Fin 22) (i : Fin 6) :
    Dense.within (Posting.scatter P k j v m) u l i =
      if k = u ∧ j = l then Dense.within P u l i + Posting.product m (slot v i)
      else Dense.within P u l i := by
  by_cases h : k = u ∧ j = l
  · obtain ⟨rfl,rfl⟩ := h
    fin_cases i <;> simp [Posting.scatter,within_increment,slot]
  · simp only [Posting.scatter,within_increment,← and_assoc,h,if_false,false_and]

theorem expand_scatter (p : Grid n) (k : Fin n) (j : Fin 22) (v : PriceRows.Block)
    (m : UInt64) :
    (p.scatter k j v m).expand = Posting.scatter p.expand k j v m := by
  apply sheet_eq
  intro u l i
  rw [within_scatter,within_expand,within_expand]
  by_cases h : k = u ∧ j = l
  · obtain ⟨rfl,rfl⟩ := h
    simp [Grid.read,Grid.scatter,get_bump]
  · have ne : k.val * 22 + j.val ≠ u.val * 22 + l.val := by omega
    simp [Grid.read,Grid.scatter,Array.getElem_set,h,ne]

end N18.Radial.Fast.Refine.Latitude.Chunks
