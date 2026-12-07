import StageThreeTaylor

/-! An exact finite-jet expression for each Gaussian contour sample. -/
noncomputable section
namespace OMA.StageThreeCubicKernelJet

open Complex StageThreeTaylor
open scoped PowerSeries

def kernelJet (u b : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.C (Complex.exp (u^2/32)) *
    (PowerSeries.rescale (-u*b/16) (PowerSeries.exp ℂ) *
      (PowerSeries.rescale (b^2/32) (PowerSeries.exp ℂ)).subst (PowerSeries.X^2)) *
    (PowerSeries.C u - PowerSeries.C b * PowerSeries.X)⁻¹

/-- Both contour centers use this identity, with b equal to 1 or -1. -/
theorem jet_kernel {u : ℂ} (hu : u ≠ 0) (b : ℂ) :
    jet 0 (fun h : ℂ => Complex.exp ((u-b*h)^2/32)/(u-b*h)) = kernelJet u b := by
  have he : (fun h : ℂ => Complex.exp ((u-b*h)^2/32)) =
      fun h => Complex.exp (u^2/32) *
        (Complex.exp ((-u*b/16)*h) * Complex.exp ((b^2/32)*h^2)) := by
    funext h
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have hq : jet 0 (fun h : ℂ => Complex.exp ((b^2/32)*h^2)) =
      (PowerSeries.rescale (b^2/32) (PowerSeries.exp ℂ)).subst (PowerSeries.X^2) := by
    rw [StageThreeTaylor.comp_zero (f := fun x : ℂ => Complex.exp ((b^2/32)*x))
      (g := fun h : ℂ => h^2) (by fun_prop) (by fun_prop) (by simp),
      expLinear, StageThreeTaylor.pow (f := fun h : ℂ => h) (by fun_prop) 2, identity]
  have hn : jet 0 (fun h : ℂ => Complex.exp ((u-b*h)^2/32)) =
      PowerSeries.C (Complex.exp (u^2/32)) *
        (PowerSeries.rescale (-u*b/16) (PowerSeries.exp ℂ) *
          (PowerSeries.rescale (b^2/32) (PowerSeries.exp ℂ)).subst (PowerSeries.X^2)) := by
    rw [he, StageThreeTaylor.mul (f := fun _ : ℂ => Complex.exp (u^2/32))
      (g := fun h : ℂ => Complex.exp ((-u*b/16)*h) * Complex.exp ((b^2/32)*h^2))
      analyticAt_const (by fun_prop), constant,
      StageThreeTaylor.mul (f := fun h : ℂ => Complex.exp ((-u*b/16)*h))
        (g := fun h : ℂ => Complex.exp ((b^2/32)*h^2)) (by fun_prop) (by fun_prop),
      expLinear, hq]
  have hd : jet 0 (fun h : ℂ => u-b*h) =
      PowerSeries.C u - PowerSeries.C b * PowerSeries.X := by
    rw [StageThreeTaylor.sub (f := fun _ : ℂ => u) (g := fun h : ℂ => b*h)
      analyticAt_const (by fun_prop), constant,
      StageThreeTaylor.mul (f := fun _ : ℂ => b) (g := fun h : ℂ => h)
        analyticAt_const (by fun_prop), constant, identity]
  rw [StageThreeTaylor.div (f := fun h : ℂ => Complex.exp ((u-b*h)^2/32))
    (g := fun h : ℂ => u-b*h) (by fun_prop) (by fun_prop) (by simpa using hu), hn, hd]
  rfl

theorem coeff_kernel {u : ℂ} (hu : u ≠ 0) (b : ℂ) (j : ℕ) :
    StageThreeCauchy.coeff (fun h : ℂ => Complex.exp ((u-b*h)^2/32)/(u-b*h)) 0 j =
      PowerSeries.coeff j (kernelJet u b) := by
  have h := congrArg (PowerSeries.coeff j) (jet_kernel hu b)
  simpa only [coeff_jet, StageThreeCauchy.coeff] using h

end OMA.StageThreeCubicKernelJet

#print axioms OMA.StageThreeCubicKernelJet.jet_kernel
#print axioms OMA.StageThreeCubicKernelJet.coeff_kernel
