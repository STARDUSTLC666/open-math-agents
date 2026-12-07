import StageThreeQuadraticReplay

namespace OMA.StageThreeQuadraticNeg4
open StageThreeQuadraticReplay StageThreeQuadraticBoxes
open StageThreeQuadraticLogData StageThreeSeriesBoxes StageThreeRationalBoxes
open StageThreeFixed (Box)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private abbrev d : StageTwoRows.Model := .neg4
private def table : Array Box := #[
  ⟨1161124335247158470116016008245, 1161124335247158470116016009285⟩,
  ⟨1713075987617476892737191882874, 1713075987617476892737191890382⟩,
  ⟨1211929964642365613044124881896, 1211929964642365613044124890997⟩,
  ⟨562416311476154286480169764770, 562416311476154286480169771886⟩,
  ⟨195032345430203158842322303710, 195032345430203158842322308528⟩,
  ⟨54084609725326331091685713865, 54084609725326331091685717479⟩,
  ⟨12496829645967269935035148132, 12496829645967269935035151365⟩,
  ⟨2474884223781915543161463731, 2474884223781915543161466887⟩,
  ⟨428866938535347975260773976, 428866938535347975260777168⟩,
  ⟨66059613032777725252228216, 66059613032777725252231481⟩,
  ⟨9157791623470239343116945, 9157791623470239343120210⟩,
  ⟨1154128057811889932869213, 1154128057811889932872502⟩,
  ⟨133330069420380583806611, 133330069420380583809915⟩,
  ⟨14218052295904791312022, 14218052295904791315334⟩,
  ⟨1407886607544842986193, 1407886607544842989510⟩,
  ⟨130116320807374205319, 130116320807374208642⟩,
  ⟨11273720801385616806, 11273720801385620133⟩,
  ⟨919335096235439334, 919335096235442667⟩,
  ⟨70803828331812604, 70803828331815940⟩,
  ⟨5166050399913995, 5166050399917338⟩,
  ⟨358083312093388, 358083312096732⟩,
  ⟨23638517489671, 23638517493020⟩,
  ⟨1489542968798, 1489542972152⟩,
  ⟨89780210942, 89780214300⟩,
  ⟨5185906980, 5185910341⟩,
  ⟨287566146, 287569515⟩,
  ⟨15331155, 15334524⟩,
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
    (hl : ∀ m, 0 < m → m ≤ 2052 →
      StageThreeFixed.Contains (logBox m) (Real.log m)) :
    RowPass d :=
  pass_of_replay d (by decide) table hrat hl rfl checked_sum checked_near

end OMA.StageThreeQuadraticNeg4

#print axioms OMA.StageThreeQuadraticNeg4.pass
