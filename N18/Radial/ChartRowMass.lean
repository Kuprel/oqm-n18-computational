import N18.Radial.ChartSwitch

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Middle
open Real Threshold Mesh


/-- Both choices of initial profile must be tested at the common seam. -/
def atTilt (S T : Profile) (d c t : ℝ) : Field :=
  fun s b α φ => density S.shape T.shape s b d (c/d) c t α φ

theorem normalization (S T : Profile) {d c t : ℝ} (hd : 0 < d) (hu : d < 1)
    (hc : c ∈ Icc 0 d) (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (realize (atTilt S T d c t)) tableLaw ∧
      (∫ x, realize (atTilt S T d c t) x ∂tableLaw) = 1 := by
  let p := (1+c)/2
  let q := (1+d)/2
  have hp : 1/2 ≤ p := by dsimp [p]; linarith only [hc.1]
  have h' : p < 1 := by dsimp [p]; linarith only [hc.2,hu]
  have hq : 1/2 ≤ q := by dsimp [q]; linarith only [hd]
  have hq' : q < 1 := by dsimp [q]; linarith only [hu]
  have he : p = blend (c/d) (1/2) q := by
    dsimp [p,q,blend]
    field_simp
    ring
  let P := preparation (fun _ => S)
  let Q := preparation (fun _ => T)
  let u := tilt t ht
  let f := mixedPrep hp h' P Q (1/2) q (c/d) u
  have hInt (a) : Integrable (f a) (both uniform) :=
    mixedPrep_int hp h' P Q (1/2) q (c/d) u a
  have hS (a) : Integrable (split (f a)) tableLaw := split_integrable (hInt a)
  have hM (a) : (∫ x, split (f a) x ∂tableLaw) = prior p u a := by
    rw [tableLaw,split_mass (hInt a)]
    exact mixedPrep_mass hp h' P Q (1/2) q (c/d) he le_rfl (by norm_num) hq hq'
      (div_nonneg hc.1 hd.le) ((div_le_one hd).mpr hc.2) responses u a
  have h : Represents (fun x => split (f true) x + split (f false) x) (atTilt S T d c t) := by
    intro R hR s b
    have e := price hp h' ht hR (fun _ => S) (fun _ => T) q (c/d) s b
    rw [show bias q = d by unfold bias q; ring,show bias p = c by unfold bias p; ring] at e
    exact e
  refine ⟨((hS true).add (hS false)).congr h.ae,?_⟩
  rw [← integral_congr_ae h.ae,integral_add (hS true) (hS false),hM,hM,prior_add]

end Chart.Middle
end
end N18.Interpolation.LabelLaw.Ball
