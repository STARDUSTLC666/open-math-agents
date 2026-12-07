import StageThreeCubicKernelJet
import StageThreeCubicGrid

/-! Exact finite power-series evaluation of the two cubic contour sums. -/
noncomputable section
namespace OMA.StageThreeCubicSampleJet

set_option maxRecDepth 4000

open Complex NumberField StageThreeTaylor
open StageThreeCubicDirichlet StageThreeCubicContour StageThreeCubicError
open StageThreeGaussian (gaussian)
open StageThreeCubicGrid StageThreeCubicKernelJet
open scoped PowerSeries

variable (K : Type) [Field K] [NumberField K]

def node (n : ℤ) : ℂ := line 10 ((1/5)*(n : ℝ))

def sampleWeight (N : ℕ) (n : ℤ) : ℂ :=
  node n * (node n-1) * arch K (node n) * finiteZeta K N (node n)

def sample (N : ℕ) (a b : ℂ) (n : ℤ) (h : ℂ) : ℂ :=
  rightIntegrand K (finiteZeta K N) (a+b*h) (node n)

def sampleJet (N : ℕ) (a b : ℂ) (n : ℤ) : ℂ⟦X⟧ :=
  PowerSeries.C (sampleWeight K N n) * kernelJet (node n-a) b

private theorem node_ne (a : ℂ) (ha : a.re < 10) (n : ℤ) : node n-a ≠ 0 := by
  intro e
  have h := congrArg Complex.re (sub_eq_zero.mp e)
  simp only [node, line_re] at h
  linarith

theorem sample_analytic (N : ℕ) (a b : ℂ) (ha : a.re < 10) (n : ℤ) :
    AnalyticAt ℂ (sample K N a b n) 0 := by
  unfold sample rightIntegrand gaussian
  apply AnalyticAt.div (by fun_prop) (by fun_prop)
  simpa using node_ne a ha n

theorem jet_sample (N : ℕ) (a b : ℂ) (ha : a.re < 10) (n : ℤ) :
    jet 0 (sample K N a b n) = sampleJet K N a b n := by
  have he : sample K N a b n = fun h : ℂ =>
      sampleWeight K N n * (exp (((node n-a)-b*h)^2/32)/((node n-a)-b*h)) := by
    funext h
    unfold sample rightIntegrand gaussian sampleWeight
    rw [show node n-(a+b*h) = (node n-a)-b*h by ring]
    ring
  rw [he, StageThreeTaylor.mul (f := fun _ : ℂ => sampleWeight K N n)
    (g := fun h : ℂ => exp (((node n-a)-b*h)^2/32)/((node n-a)-b*h))
    analyticAt_const (by
      apply AnalyticAt.div (by fun_prop) (by fun_prop)
      simpa using node_ne a ha n), constant, jet_kernel (node_ne a ha n)]
  rfl

def gridJet (N : ℕ) (a b : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.C (1/5 : ℂ) * (sampleJet K N a b 0 +
    ∑ j ∈ Finset.range 720, (sampleJet K N a b ((j : ℤ)+1) +
      sampleJet K N a b (-((j : ℤ)+1))))

private theorem grid_eq (N : ℕ) (a b h : ℂ) :
    finiteGrid K N (a+b*h) = (1/5 : ℂ) * (sample K N a b 0 h +
      ∑ j ∈ Finset.range 720, (sample K N a b ((j : ℤ)+1) h +
        sample K N a b (-((j : ℤ)+1)) h)) := by
  unfold finiteGrid StageThreeGaussianGridTail.centerSum StageThreeGaussianGridTail.pair
  change (1/5 : ℝ) • (sample K N a b 0 h +
    ∑ j ∈ Finset.range 720, (sample K N a b ((j : ℤ)+1) h +
      sample K N a b (-((j : ℤ)+1)) h)) = _
  simp only [Complex.real_smul]
  norm_num

theorem grid_analytic (N : ℕ) (a b : ℂ) (ha : a.re < 10) :
    AnalyticAt ℂ (fun h => finiteGrid K N (a+b*h)) 0 := by
  simp only [grid_eq]
  exact analyticAt_const.mul ((sample_analytic K N a b ha 0).add
    (Finset.analyticAt_fun_sum _ (fun j _ =>
      (sample_analytic K N a b ha ((j : ℤ)+1)).add
        (sample_analytic K N a b ha (-((j : ℤ)+1))))))

/-- The full 1,441-point sum reduces exactly to algebraic power-series operations. -/
theorem jet_grid (N : ℕ) (a b : ℂ) (ha : a.re < 10) :
    jet 0 (fun h => finiteGrid K N (a+b*h)) = gridJet K N a b := by
  let p (j : ℕ) (h : ℂ) := sample K N a b ((j : ℤ)+1) h +
    sample K N a b (-((j : ℤ)+1)) h
  have hp (j : ℕ) : AnalyticAt ℂ (p j) 0 :=
    (sample_analytic K N a b ha ((j : ℤ)+1)).add
      (sample_analytic K N a b ha (-((j : ℤ)+1)))
  have hsum : AnalyticAt ℂ (fun h => ∑ j ∈ Finset.range 720, p j h) 0 :=
    Finset.analyticAt_fun_sum _ (fun j _ => hp j)
  simp only [grid_eq]
  change jet 0 (fun h => (1/5 : ℂ) * (sample K N a b 0 h +
    ∑ j ∈ Finset.range 720, p j h)) = _
  rw [StageThreeTaylor.mul (f := fun _ : ℂ => (1/5 : ℂ))
    (g := fun h => sample K N a b 0 h + ∑ j ∈ Finset.range 720, p j h)
    analyticAt_const ((sample_analytic K N a b ha 0).add hsum), constant,
    StageThreeTaylor.add (sample_analytic K N a b ha 0) hsum, jet_sample K N a b ha 0,
    StageThreeTaylor.sum _ p (fun j _ => hp j)]
  unfold gridJet
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [p]
  rw [StageThreeTaylor.add (sample_analytic K N a b ha ((j : ℤ)+1))
    (sample_analytic K N a b ha (-((j : ℤ)+1))),
    jet_sample K N a b ha, jet_sample K N a b ha]

def xiJet : ℂ⟦X⟧ :=
  (gridJet K 8192 2 1 + gridJet K 8192 (-1) (-1)) *
    PowerSeries.C ((2*(Real.pi : ℂ))⁻¹)

/-- The two centers are 2+h and -1-h, with opposite signs in the kernel. -/
theorem jet_xiApproximation : jet 2 (xiApproximation K) = xiJet K := by
  have hleft := grid_analytic K 8192 2 1 (by norm_num)
  have hright := grid_analytic K 8192 (-1) (-1) (by norm_num)
  have he : (fun h : ℂ => xiApproximation K (2+h)) =
      fun h : ℂ => (finiteGrid K 8192 (2+1*h) + finiteGrid K 8192 (-1+(-1)*h)) *
        (2*(Real.pi : ℂ))⁻¹ := by
    funext h
    unfold xiApproximation
    rw [show 1-(2+h) = -1+(-1)*h by ring]
    simp only [one_mul, div_eq_mul_inv]
  rw [← StageThreeTaylor.shift, he, StageThreeTaylor.mul
    (f := fun h => finiteGrid K 8192 (2+1*h) + finiteGrid K 8192 (-1+(-1)*h))
    (g := fun _ : ℂ => (2*(Real.pi : ℂ))⁻¹)
    (hleft.add hright) analyticAt_const,
    StageThreeTaylor.add hleft hright, constant,
    jet_grid K 8192 2 1 (by norm_num), jet_grid K 8192 (-1) (-1) (by norm_num)]
  rfl

end OMA.StageThreeCubicSampleJet

#print axioms OMA.StageThreeCubicSampleJet.jet_sample
#print axioms OMA.StageThreeCubicSampleJet.jet_grid
#print axioms OMA.StageThreeCubicSampleJet.jet_xiApproximation
