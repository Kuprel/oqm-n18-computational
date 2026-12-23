import N18.Majority.Paths
import N18.Majority.Balance

/-! # A single probability law for every tilt -/
noncomputable section
namespace N18.Majority
open Harmonic (U)

variable {g : Spec} {b : Budget}

theorem north_good (a : weightsOK g = true) (p : Hat) (hp : p ∈ northHats g) :
    p.good = true := by
  simp only [weightsOK,Bool.and_eq_true] at a
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨n,k⟩ := sweep_each a.1.1.2 hq
  exact ((Bool.and_eq_true ..).mp k).1

theorem partners_good (a : weightsOK g = true) (p : Hat) (hp : p ∈ partnerHats g) :
    p.good = true := by
  simp only [weightsOK,Bool.and_eq_true] at a
  obtain ⟨q,hq,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨n,k⟩ := sweep_each a.1.2 hq
  simp only [tripleArea,Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨⟨k₁,k₂⟩,k₃⟩,k₄⟩,k₅⟩,_⟩ := k
  simp [tripleHats] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption

theorem roll_le (a : weightsOK g = true) {p : Triple} (hp : p ∈ g.ts) :
    p.roll ≤ g.south.length := by
  simp only [weightsOK,Bool.and_eq_true] at a
  obtain ⟨n,k⟩ := sweep_each a.1.2 hp
  simp only [tripleArea,Bool.and_eq_true,decide_eq_true_eq] at k
  exact k.2.2.2.2.2.2

def normN (g : Spec) := reference (northHats g)
def normF (g : Spec) := reference (partnerHats g)

structure Calibrated (g : Spec) (p : Vertex) : Prop where
  reserve : pairing rho (normN g) = 1
  total : main p.law (normN g) (normF g) = 1
  zero : blank p.law = true

theorem mesh_test {vs : List Vertex} {fs : List String} (a : auditMesh g vs fs = true) :
    weightsOK g = true ∧ (∀ p ∈ vs, Calibrated g p) ∧ ∀ f ∈ fs, feeZero g f = true := by
  simp only [auditMesh,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := a
  refine ⟨ha,fun p hp => ?_,List.all_eq_true.mp hd⟩
  have h := List.all_eq_true.mp hc p hp
  constructor
  · rw [normN,← counted (north_good ha)]
    exact normalized hb
  · rw [normN,normF,← counted (north_good ha),← counted (partners_good ha)]
    exact balances_ok hb h
  · exact ((Bool.and_eq_true ..).mp h).1

theorem Routes.northOk (h : Routes b g) {p : North} (hp : p ∈ g.ns) : Enclosure p.b :=
  Band.encloses (h.goodN p hp)

structure Triple.Ok (p : Triple) : Prop where
  low : Enclosure p.low
  high : Enclosure p.high
  upper : tripleY p ≤ 1
  l : p.low.Z = 2*tripleY p/3
  r : p.high.Z = (2+tripleY p)/3

theorem Routes.southOk (h : Routes b g) {p : Triple} (hp : p ∈ g.ts) : p.Ok := by
  have k := h.goodF p hp
  simp only [tripleShape,Bool.and_eq_true,decide_eq_true_eq] at k
  obtain ⟨⟨a,c⟩,e,f,t⟩ := k
  refine ⟨Band.encloses a,Band.encloses c,?_,?_,?_⟩
  · rw [tripleY,Harmonic.coord,div_le_one Harmonic.u_pos]
    exact_mod_cast e
  · rw [Band.Z,f,tripleY,Harmonic.coord,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · rw [Band.Z,t,tripleY,Harmonic.coord,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have := Harmonic.u_pos
    field_simp

#print axioms mesh_test
end N18.Majority
