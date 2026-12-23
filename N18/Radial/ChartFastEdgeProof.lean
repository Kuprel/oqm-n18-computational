import N18.Radial.ChartFastEdgeBasic
import N18.Radial.ChartFastEdges

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart

namespace Edges

variable {n : ℕ} {l r : Tree} {L R : Compiled}

theorem node_ok (v : Word) (hl : Good n l L) (hr : Good n r R) :
    Good (n+1) (.node v l r) (L.step v R) := by
  have hp : L.pre.size = size n := hl.len false
  have hq : R.post.size = size n := hr.len true
  have ht : L.post.size = size n := hl.len true
  have hu : R.pre.size = size n := hr.len false
  constructor
  · intro s
    cases s <;> simp [Compiled.side,Compiled.step,size,hp,hq,ht,hu,Nat.add_assoc]
  · intro s
    cases s <;> simp [Compiled.side,Compiled.step]
  · intro p h
    cases p <;> simp [whole] at h
    rfl
  · intro s p i h
    cases p with
    | full x =>
      simp only [border,Option.some.injEq] at h
      subst i
      cases s <;> simp [size,Compiled.side,Compiled.step,Tree.run]
    | stop x => simp [border] at h
    | left x a =>
      cases s
      · simp [border] at h
        obtain ⟨j,e,rfl⟩ := h
        obtain ⟨u,b⟩ := hl.edge false _ _ e
        change L.pre[j]? = _ at b
        refine ⟨by rw [size]; omega,?_⟩
        simp only [Compiled.side,Bool.false_eq_true,if_false,Compiled.step,Tree.run]
        rw [at_front _ _ _ _ _ (hp ▸ u),b]
      · simp [border] at h
    | right x a =>
      cases s
      · simp [border] at h
      · simp [border] at h
        obtain ⟨j,e,rfl⟩ := h
        obtain ⟨u,b⟩ := hr.edge true _ _ e
        change R.post[j]? = _ at b
        refine ⟨by rw [size]; omega,?_⟩
        simp only [Compiled.side,if_true,Compiled.step,Tree.run]
        rw [at_front _ _ _ _ _ (hq ▸ u),b]
    | both x a b =>
      cases s
      · by_cases k : whole n a = true
        · simp [border,k] at h
          obtain ⟨j,e,rfl⟩ := h
          obtain ⟨u,g⟩ := hr.edge false _ _ e
          change R.pre[j]? = _ at g
          refine ⟨by rw [size]; omega,?_⟩
          simp only [Compiled.side,Bool.false_eq_true,if_false,Compiled.step,Tree.run]
          rw [← hp,at_back,g,hl.all a k]
          rfl
        · simp [border,k] at h
      · by_cases k : whole n b = true
        · simp [border,k] at h
          obtain ⟨j,e,rfl⟩ := h
          obtain ⟨u,g⟩ := hl.edge true _ _ e
          change L.post[j]? = _ at g
          refine ⟨by rw [size]; omega,?_⟩
          simp only [Compiled.side,if_true,Compiled.step,Tree.run]
          rw [← hq,at_back,g,hr.all b k]
          rfl
        · simp [border,k] at h
  · intro p
    cases p with
    | stop x => rfl
    | full x => rfl
    | left x p => exact hl.correct p
    | right x p => exact hr.correct p
    | both x a b =>
      rw [mark]
      cases e : border true n a with
      | none => rfl
      | some i =>
        cases f : border false n b with
        | none => rfl
        | some j =>
          have u : L.post[i]? = _ := (hl.edge true _ _ e).2
          have w : R.pre[j]? = _ := (hr.edge false _ _ f).2
          simp only [Compiled.step,run,u,w,Option.getD_some,Tree.run]

theorem prepare_ok {t : Tree} {c : Compiled} (h : prepare n t = some c) : Good n t c := by
  induction n generalizing t c with
  | zero =>
    cases t <;> simp only [prepare,Option.some.injEq,reduceCtorEq] at h
    subst c
    exact leaf_ok _ _
  | succ n ih =>
    cases t with
    | leaf => simp [prepare] at h
    | node v l r =>
      rw [prepare] at h
      cases e : prepare n l <;> cases f : prepare n r <;> simp [e,f] at h
      subst c
      exact node_ok v (ih e) (ih f)

end Edges
end N18.Radial.Fast
