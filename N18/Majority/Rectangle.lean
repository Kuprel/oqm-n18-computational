import N18.Majority.Portions

/-! # The disintegration identity for one rectangular grid -/
noncomputable section
namespace N18.Majority
open Wheel Mean Real
open Harmonic (total total_eq total_mul_left total_mul total_add)

variable {α β : Type} {m : ℕ} [NeZero m] {xs : List α} {z : α → ℝ} {R : α → α → Prop}
  {w : Window α} {full : Bool} {f : Test}

theorem Mean.vertical (u : Mean β) (ws : List (Window α)) (z : α → ℝ) (x : ℝ)
    (g : α → β → ℝ) :
    u (fun y => atHeight ws z x (fun p => g p y)) = atHeight ws z x (fun p => u (g p)) := by
  simp only [atHeight,u.list,u.mul]

theorem vertical_mul (ws : List (Window α)) (z : α → ℝ) (x : ℝ) (g : α → ℝ) (r : ℝ) :
    atHeight ws z x (fun p => g p*r) = atHeight ws z x g * r := by
  simp only [atHeight,← mul_assoc,total_mul]

theorem Covering.mono (h : Covering z R xs) (x : ℝ) {f g : α → ℝ} (e : ∀ p ∈ xs, f p ≤ g p) :
    atHeight (windows z 0 xs) z x f ≤ atHeight (windows z 0 xs) z x g :=
  Harmonic.total_mono _ fun _ hw =>
    mul_le_mul_of_nonneg_left (e _ (Window.mem hw)) ((h.window hw).pos x)

theorem Covering.limited (h : Covering z R xs) (f : α → ℝ → ℝ)
    (e : ∀ p ∈ xs, Limited (f p)) :
    Limited fun x => atHeight (windows z 0 xs) z x (fun p => f p x) :=
  Limited.list _ _ fun _ hw => (h.window hw).limited.mul (e _ (Window.mem hw))

def rowValue (hm : 500 ≤ m) (w : Window α) (z : α → ℝ) (f : Test)
    (c : CircleIx m → ℝ) :=
  w.area * equip _ fun i => c i * fraction hm w z f i

def onCircle (hm : 500 ≤ m) (f : ℝ → ℝ) (c : CircleIx m → ℝ) :=
  equip _ fun i => c i * tube hm i f

theorem rowValue_eq (hm : 500 ≤ m) (hw : w.Ok z) (hf : Admits full f) (c : CircleIx m → ℝ) :
    rowValue hm w z f c =
    height (fun x => w.coefficient z x * onCircle hm (f x) c) := by
  unfold rowValue onCircle
  simp only [← (equip (CircleIx m)).mul]
  rw [Mean.swap height (fun i x => w.coefficient z x*(c i*tube hm i (f x)))]
  apply Mean.congr
  intro i
  have e := (hw.bounds (f:=fun x => tube hm i (f x))
    (fun x => Mean.unit _ (hf.range x))).2.2
  rw [show (fun x => w.coefficient z x*(c i*tube hm i (f x))) =
    (fun x => c i*(w.coefficient z x*tube hm i (f x))) by funext;ring,
    height.mul,← e,fraction]
  ring

theorem circle_eq (hm : 500 ≤ m) {f : ℝ → ℝ} (hp : Function.Periodic f (2*π))
    (c : CircleIx m → ℝ) :
    onCircle hm f c =
    orbit m (fun p => roundAt hm p.2 (fun j => c (rounded p j)) * f (actual p)) := by
  have h (i : CircleIx m) : Function.Periodic (fun t => c i*f t) (2*π) :=
    fun t => congrArg (c i * ·) (hp t)
  simpa only [onCircle,Mean.mul,Mean.right] using (condition hm (fun i t => c i*f t) h).symm

theorem rectangle (hm : 500 ≤ m) (h : Covering z R xs) (hf : Admits full f)
    (c : α → CircleIx m → ℝ) :
    total (windows z 0 xs) (fun w => rowValue hm w z f (c w.point)) =
    height (fun x => atHeight (windows z 0 xs) z x (fun p => onCircle hm (f x) (c p))) := by
  unfold atHeight
  rw [height.list]
  exact total_eq _ fun _ hw => rowValue_eq _ (h.window hw) hf _

theorem circle_limited (hm : 500 ≤ m) (hf : Admits full f) (c : CircleIx m → ℝ) :
    Limited (fun x => onCircle hm (f x) c) := by
  simp only [onCircle,Mean.equip_eq,div_eq_mul_inv]
  refine Limited.mul (Limited.sum _ _ ?_) (Limited.const _)
  intro i _
  exact (Limited.const (c i)).mul (Limited.range (fun x => (tube hm i).unit (hf.range x)))

#print axioms rectangle
#print axioms circle_eq
end N18.Majority
