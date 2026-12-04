import StageTwoCenteredTail

/-! One more period cancellation, with a boundary term for the even characters. -/
noncomputable section
namespace OMA.StageTwoThirdTail
open Filter Set StageTwoRows StageTwoQuadraticTables StageTwoCharacterConstant
open StageTwoQuadraticSlope StageTwoCharacterTail StageTwoMoment StageTwoCenteredTail
open scoped Topology

def nu30 : Model → ℤ | .pos5 => 12 | .pos8 => 30 | .pos12 => 60 | _ => 0
def nu (d : Model) : ℝ := (nu30 d:ℝ)/30
def thirdPrim (d : Model) (r : ZMod (modulus d)) : ℤ :=
  ((List.range r.val).map (fun i => 5*prim d ((i+1:ℕ):ZMod (modulus d))-nu30 d)).sum
private def pseq (d : Model) (n : ℕ) : ℝ := (prefixSum d n : ℤ)
private def qseq (d : Model) (n : ℕ) : ℝ := (prim d n : ℝ)/6
private def tseq (d : Model) (n : ℕ) : ℝ := (thirdPrim d n : ℝ)/30
private theorem profile (d : Model) (hd : d ≠ .rat) : ∀ r : ZMod (modulus d),
    prefixSum d (r+1) = prefixSum d r + val d r ∧
    prim d (r+1) = prim d r + 6*prefixSum d (r+1)-meanSix d ∧
    thirdPrim d (r+1) = thirdPrim d r + 5*prim d (r+1)-nu30 d ∧ |thirdPrim d r| ≤ 600 := by
  cases d <;> first | exact (hd rfl).elim | decide +kernel

private theorem steps (d : Model) (hd : d ≠ .rat) (n : ℕ) :
    pseq d (n+1) = pseq d n + (sgn d n:ℝ) ∧ qseq d (n+1) = qseq d n + pseq d (n+1) - mean d ∧
    tseq d (n+1) = tseq d n + qseq d (n+1)-nu d ∧ |tseq d n| ≤ 20 := by
  obtain ⟨a,b,c,h⟩ := profile d hd (n:ZMod (modulus d))
  have eq : val d n = sgn d n := by simp only [sgn,val,ZMod.val_natCast]
  have rb := congrArg (fun z : ℤ => (z:ℝ)) b
  have rc := congrArg (fun z : ℤ => (z:ℝ)) c
  push_cast at rb rc
  refine ⟨?_,?_,?_,?_⟩
  · simp only [pseq,Nat.cast_add_one,← eq,← Int.cast_add,a]
  · simp only [pseq,qseq,mean,Nat.cast_add_one]; linarith only [rb]
  · simp only [qseq,tseq,nu,Nat.cast_add_one]; linarith only [rc]
  · have hh : |(thirdPrim d n:ℝ)| ≤ 600 := by exact_mod_cast h
    rw [tseq,abs_div]; norm_num; linarith only [hh]

private theorem boundary (d : Model) (k : ℕ) : pseq d (cut+k*cut)=0 ∧ qseq d (cut+k*cut)=0 ∧ tseq d (cut+k*cut)=0 := by
  have h : (cut:ZMod (modulus d))=0 := by cases d <;> decide +kernel
  have a : prefixSum d 0=0 := by cases d <;> decide +kernel
  have b : prim d 0=0 := by cases d <;> decide +kernel
  have c : thirdPrim d 0=0 := by cases d <;> decide +kernel
  simp only [pseq,qseq,tseq,Nat.cast_add,Nat.cast_mul,h,mul_zero,add_zero,a,b,c,Int.cast_zero,zero_div,and_self]

def gap (j n : ℕ) : ℝ := weight j n-weight j (n+1:ℕ)
def secondGap (j n : ℕ) : ℝ := gap j n-gap j (n+1)

theorem centered (d : Model) (hd : d ≠ .rat) (j : ℕ)
    (hpos : ∀ n, cut ≤ n → 0 ≤ secondGap j n)
    (hdec : ∀ n, cut ≤ n → secondGap j (n+1) ≤ secondGap j n) :
    |cmoment d j - part d j cut - mean d*weight j cut - nu d*gap j cut| ≤ 20*secondGap j cut := by
  let w (i : ℕ) := weight j i
  let R (i : ℕ) := part d j i-part d j cut-(pseq d i-mean d)*w i-mean d*w cut-
    (qseq d i-nu d)*gap j i-nu d*gap j cut-tseq d i*secondGap j i
  obtain ⟨p0,q0,t0⟩ : pseq d cut=0 ∧ qseq d cut=0 ∧ tseq d cut=0 := by simpa using boundary d 0
  have finite (k : ℕ) : |R (cut+k)| ≤ 20*(secondGap j cut-secondGap j (cut+k)) := by
    induction k with
    | zero => simp [R,p0,q0,t0]
    | succ k ih =>
      let n := cut+k
      have hn : cut ≤ n := Nat.le_add_right ..
      obtain ⟨hp,hq,ht,_⟩ := steps d hd n
      have step : part d j (n+1) = part d j n+(sgn d n:ℝ)*w n := by simp [part,Finset.sum_range_succ,signed,w]
      have diff : R (n+1) = R n + tseq d (n+1)*(secondGap j n-secondGap j (n+1)) := by
        dsimp only [R]; rw [step,ht,hq,hp]; dsimp only [secondGap,gap,w]; ring
      change |R (n+1)| ≤ 20*(secondGap j cut-secondGap j (n+1))
      rw [diff]; apply (abs_add_le ..).trans; rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hdec n hn))]
      exact (add_le_add ih (mul_le_mul_of_nonneg_right (steps d hd (n+1)).2.2.2 (sub_nonneg.mpr (hdec n hn)))).trans_eq (by dsimp [n]; ring)
  let ix (k : ℕ) := cut+k*cut
  have bound (k : ℕ) : |part d j (ix k)-part d j cut+mean d*w (ix k)-mean d*w cut+
      nu d*gap j (ix k)-nu d*gap j cut| ≤ 20*secondGap j cut := by
    obtain ⟨hp,hq,ht⟩ := boundary d k
    have h := finite (k*cut)
    change |part d j (ix k)-part d j cut-(pseq d (ix k)-mean d)*w (ix k)-mean d*w cut-
      (qseq d (ix k)-nu d)*gap j (ix k)-nu d*gap j cut-tseq d (ix k)*secondGap j (ix k)| ≤ _ at h
    change pseq d (ix k)=0 at hp; change qseq d (ix k)=0 at hq; change tseq d (ix k)=0 at ht
    rw [hp,hq,ht] at h; simp only [zero_sub,neg_mul,sub_neg_eq_add,zero_mul,sub_zero] at h
    exact h.trans (by linarith only [hpos (ix k) (Nat.le_add_right ..)])
  have il : Tendsto ix atTop atTop := tendsto_atTop_mono (f:=id) (fun k => by change k ≤ 8400+k*8400; omega) tendsto_id
  have il1 : Tendsto (fun k => ix k+1) atTop atTop := (tendsto_add_atTop_nat 1).comp il
  have wp := (summable_moment j).tendsto_atTop_zero
  have gw : Tendsto (fun k => gap j (ix k)) atTop (𝓝 0) := by
    simpa only [gap,Function.comp_apply,Pi.sub_apply,sub_zero] using (wp.comp il).sub (wp.comp il1)
  have partl := (hasSum_moment d j).tendsto_sum_nat.comp il
  have lim0 := ((partl.sub_const (part d j cut)).add ((wp.comp il).const_mul (mean d))).sub_const (mean d*w cut)
  have lim := ((lim0.add (gw.const_mul (nu d))).sub_const (nu d*gap j cut)).abs
  simpa only [mul_zero,add_zero] using le_of_tendsto' lim bound

end OMA.StageTwoThirdTail
#print axioms OMA.StageTwoThirdTail.centered
