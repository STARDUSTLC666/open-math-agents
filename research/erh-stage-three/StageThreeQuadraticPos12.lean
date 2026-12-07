import StageThreeQuadraticReplay

namespace OMA.StageThreeQuadraticPos12
open StageThreeQuadraticReplay StageThreeQuadraticBoxes
open StageThreeQuadraticLogData StageThreeSeriesBoxes StageThreeRationalBoxes
open StageThreeFixed (Box)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private abbrev d : StageTwoRows.Model := .pos12
private def table : Array Box := #[
  ⟨10835025642767042661825366499812, 10835025642767042661825366501891⟩,
  ⟨27841248747655205295322731103093, 27841248747655205295322731166831⟩,
  ⟨35013861989582232237878927945592, 35013861989582232237878928087578⟩,
  ⟨29118591653620993497117355027174, 29118591653620993497117355199668⟩,
  ⟨18112740454960033493216337901628, 18112740454960033493216338045097⟩,
  ⟨9005598221124248365258895334906, 9005598221124248365258895426547⟩,
  ⟨3730232559924922857615088073765, 3730232559924922857615088122803⟩,
  ⟨1324250623602269753444547201645, 1324250623602269753444547226074⟩,
  ⟨411337221038753882579458469396, 411337221038753882579458482677⟩,
  ⟨113571218576971465750408669668, 113571218576971465750408678714⟩,
  ⟨28221449229708518780222382508, 28221449229708518780222390217⟩,
  ⟨6375247330644016546068695844, 6375247330644016546068703166⟩,
  ⟨1320158230168735274716366346, 1320158230168735274716373587⟩,
  ⟨252343867391879987631482670, 252343867391879987631489903⟩,
  ⟨44789355362755675995077308, 44789355362755675995084549⟩,
  ⟨7419824552734669909927559, 7419824552734669909934807⟩,
  ⟨1152348215481154468234931, 1152348215481154468242189⟩,
  ⟨168439867512215563664275, 168439867512215563671540⟩,
  ⟨23253185949202203850617, 23253185949202203857890⟩,
  ⟨3041157705494443389894, 3041157705494443397177⟩,
  ⟨377849650296048430365, 377849650296048437652⟩,
  ⟨44710528983892640366, 44710528983892647667⟩,
  ⟨5050067763113547390, 5050067763113554696⟩,
  ⟨545606389846774746, 545606389846782063⟩,
  ⟨56490872762429918, 56490872762437244⟩,
  ⟨5614981815186282, 5614981815193620⟩,
  ⟨536642525035005, 536642525042345⟩,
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
    (hl : ∀ m, 0 < m → m ≤ 6156 →
      StageThreeFixed.Contains (logBox m) (Real.log m)) :
    RowPass d :=
  pass_of_replay d (by decide) table hrat hl rfl checked_sum checked_near

end OMA.StageThreeQuadraticPos12

#print axioms OMA.StageThreeQuadraticPos12.pass
