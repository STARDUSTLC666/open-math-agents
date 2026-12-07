import StageThreeQuadraticReplay

namespace OMA.StageThreeQuadraticPos8
open StageThreeQuadraticReplay StageThreeQuadraticBoxes
open StageThreeQuadraticLogData StageThreeSeriesBoxes StageThreeRationalBoxes
open StageThreeFixed (Box)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private abbrev d : StageTwoRows.Model := .pos8
private def table : Array Box := #[
  ⟨4423380695791763712106451361722, 4423380695791763712106451363803⟩,
  ⟨9915744720096088533136700959992, 9915744720096088533136700993735⟩,
  ⟨10669346418041825327225711799207, 10669346418041825327225711857729⟩,
  ⟨7506798061750818512208048938148, 7506798061750818512208048996896⟩,
  ⟨3928222052863225755420847352842, 3928222052863225755420847395001⟩,
  ⟨1638600720813368559105301949751, 1638600720813368559105301974761⟩,
  ⟨568687057194070014126226414601, 568687057194070014126226428941⟩,
  ⟨169045965065786417270832969797, 169045965065786417270832979306⟩,
  ⟨43953593305211239480316177443, 43953593305211239480316185236⟩,
  ⟨10156899959488403560701994834, 10156899959488403560702002097⟩,
  ⟨2112211353254617701902498962, 2112211353254617701902506161⟩,
  ⟨399305511050279747796173270, 399305511050279747796180462⟩,
  ⟨69195416995761438916404656, 69195416995761438916411858⟩,
  ⟨11068372989024462143994776, 11068372989024462144002014⟩,
  ⟨1644007991770846631378674, 1644007991770846631385917⟩,
  ⟨227908261863268761762917, 227908261863268761770166⟩,
  ⟨29620141337581618751170, 29620141337581618758422⟩,
  ⟨3623139651521471572344, 3623139651521471579608⟩,
  ⟨418561575265409286841, 418561575265409294110⟩,
  ⟨45809178715094366116, 45809178715094373398⟩,
  ⟨4762875636690436686, 4762875636690443975⟩,
  ⟨471624839498338497, 471624839498345796⟩,
  ⟨44578013245987435, 44578013245994739⟩,
  ⟨4030320562995343, 4030320563002659⟩,
  ⟨349200667509581, 349200667516908⟩,
  ⟨29045694997820, 29045695005153⟩,
  ⟨2323031720088, 2323031727428⟩,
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

end OMA.StageThreeQuadraticPos8

#print axioms OMA.StageThreeQuadraticPos8.pass
