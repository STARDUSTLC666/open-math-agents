import StageThreeQuadraticReplay

namespace OMA.StageThreeQuadraticNeg8
open StageThreeQuadraticReplay StageThreeQuadraticBoxes
open StageThreeQuadraticLogData StageThreeSeriesBoxes StageThreeRationalBoxes
open StageThreeFixed (Box)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private abbrev d : StageTwoRows.Model := .neg8
private def table : Array Box := #[
  ⟨5398843644027213264763348596335, 5398843644027213264763348598416⟩,
  ⟨10981700033150388564075119263153, 10981700033150388564075119296896⟩,
  ⟨11209956953713182423815464571992, 11209956953713182423815464630514⟩,
  ⟨7684052269015933441390824615805, 7684052269015933441390824674553⟩,
  ⟨3971649861284672366906938914848, 3971649861284672366906938957007⟩,
  ⟨1647125372226869740285176335073, 1647125372226869740285176360083⟩,
  ⟨570080568784887301951162626482, 570080568784887301951162640822⟩,
  ⟨169241183957023892427557908448, 169241183957023892427557917957⟩,
  ⟨43977531987134937892082692908, 43977531987134937892082700701⟩,
  ⟨10159508669887238066266671176, 10159508669887238066266678439⟩,
  ⟨2112467211503140923024195878, 2112467211503140923024203077⟩,
  ⟨399328327086345190278937804, 399328327086345190278944996⟩,
  ⟨69197281739683768479800872, 69197281739683768479808074⟩,
  ⟨11068513683715912309720123, 11068513683715912309727361⟩,
  ⟨1644017849180707742999020, 1644017849180707743006263⟩,
  ⟨227908906370163499461115, 227908906370163499468364⟩,
  ⟨29620180850247991082732, 29620180850247991089984⟩,
  ⟨3623141931173627521028, 3623141931173627528292⟩,
  ⟨418561699477942069777, 418561699477942077046⟩,
  ⟨45809185128121216991, 45809185128121224273⟩,
  ⟨4762875951144316689, 4762875951144323978⟩,
  ⟨471624854186721714, 471624854186729013⟩,
  ⟨44578013900880716, 44578013900888020⟩,
  ⟨4030320590915406, 4030320590922722⟩,
  ⟨349200668651140, 349200668658467⟩,
  ⟨29045695042601, 29045695049934⟩,
  ⟨2323031721749, 2323031729089⟩,
]

private def exactSum := rowSum d

private theorem sum0 : table[0]? = some (exactSum 0) := by decide +kernel
private theorem sum1 : table[1]? = some (exactSum 1) := by decide +kernel
private theorem sum2 : table[2]? = some (exactSum 2) := by decide +kernel
private theorem sum3 : table[3]? = some (exactSum 3) := by decide +kernel
private theorem sum4 : table[4]? = some (exactSum 4) := by decide +kernel
private theorem sum5 : table[5]? = some (exactSum 5) := by decide +kernel
private theorem sum6 : table[6]? = some (exactSum 6) := by decide +kernel
private theorem sum7 : table[7]? = some (exactSum 7) := by decide +kernel
private theorem sum8 : table[8]? = some (exactSum 8) := by decide +kernel
private theorem sum9 : table[9]? = some (exactSum 9) := by decide +kernel
private theorem sum10 : table[10]? = some (exactSum 10) := by decide +kernel
private theorem sum11 : table[11]? = some (exactSum 11) := by decide +kernel
private theorem sum12 : table[12]? = some (exactSum 12) := by decide +kernel
private theorem sum13 : table[13]? = some (exactSum 13) := by decide +kernel
private theorem sum14 : table[14]? = some (exactSum 14) := by decide +kernel
private theorem sum15 : table[15]? = some (exactSum 15) := by decide +kernel
private theorem sum16 : table[16]? = some (exactSum 16) := by decide +kernel
private theorem sum17 : table[17]? = some (exactSum 17) := by decide +kernel
private theorem sum18 : table[18]? = some (exactSum 18) := by decide +kernel
private theorem sum19 : table[19]? = some (exactSum 19) := by decide +kernel
private theorem sum20 : table[20]? = some (exactSum 20) := by decide +kernel
private theorem sum21 : table[21]? = some (exactSum 21) := by decide +kernel
private theorem sum22 : table[22]? = some (exactSum 22) := by decide +kernel
private theorem sum23 : table[23]? = some (exactSum 23) := by decide +kernel
private theorem sum24 : table[24]? = some (exactSum 24) := by decide +kernel
private theorem sum25 : table[25]? = some (exactSum 25) := by decide +kernel
private theorem sum26 : table[26]? = some (exactSum 26) := by decide +kernel

private theorem checked_sum (j : Fin 27) : table[j.val]? = some (rowSum d j) := by
  fin_cases j
  · exact sum0
  · exact sum1
  · exact sum2
  · exact sum3
  · exact sum4
  · exact sum5
  · exact sum6
  · exact sum7
  · exact sum8
  · exact sum9
  · exact sum10
  · exact sum11
  · exact sum12
  · exact sum13
  · exact sum14
  · exact sum15
  · exact sum16
  · exact sum17
  · exact sum18
  · exact sum19
  · exact sum20
  · exact sum21
  · exact sum22
  · exact sum23
  · exact sum24
  · exact sum25
  · exact sum26

private def approximant := rowApprox d table

private theorem checked_near (j : ℕ) (hj : j < 27) :
    Near (scaledBox approximant j) (rowCenter d j) := by
  interval_cases j
  all_goals decide +kernel

theorem pass (hrat : Sound StageThreeRationalReplay.checkedInputs
      (StageThreeTaylor.jet 2 (StageThreeRationalAnalytic.approximation 1 512)))
    (hl : ∀ m, 0 < m → m ≤ 4104 →
      StageThreeFixed.Contains (logBox m) (Real.log m)) :
    RowPass d :=
  pass_of_replay d (by decide) table hrat hl rfl checked_sum checked_near

end OMA.StageThreeQuadraticNeg8

#print axioms OMA.StageThreeQuadraticNeg8.pass
