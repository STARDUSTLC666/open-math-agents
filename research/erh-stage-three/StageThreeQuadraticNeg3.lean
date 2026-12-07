import StageThreeQuadraticReplay

namespace OMA.StageThreeQuadraticNeg3
open StageThreeQuadraticReplay StageThreeQuadraticBoxes
open StageThreeQuadraticLogData StageThreeSeriesBoxes StageThreeRationalBoxes
open StageThreeFixed (Box)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private abbrev d : StageTwoRows.Model := .neg3
private def table : Array Box := #[
  ⟨557110390875747060486804423731, 557110390875747060486804424770⟩,
  ⟨708232760943277837270291685922, 708232760943277837270291690479⟩,
  ⟨415423832984393673763948162241, 415423832984393673763948166830⟩,
  ⟨155678754646989840682893730468, 155678754646989840682893734041⟩,
  ⟨43073872592749813037872580490, 43073872592749813037872583422⟩,
  ⟨9493012083144284406437727162, 9493012083144284406437729893⟩,
  ⟨1740226110917265119357419510, 1740226110917265119357422296⟩,
  ⟨273205397406314066333384951, 273205397406314066333387820⟩,
  ⟨37524963328923792738813583, 37524963328923792738816496⟩,
  ⟨4580896761876430349715669, 4580896761876430349718628⟩,
  ⟨503260899143811055517245, 503260899143811055520221⟩,
  ⟨50263883865107296740587, 50263883865107296743591⟩,
  ⟨4601701365605829739174, 4601701365605829742202⟩,
  ⟨388881133904072047023, 388881133904072050053⟩,
  ⟨30516783885134449253, 30516783885134452281⟩,
  ⟨2235052120790074579, 2235052120790077612⟩,
  ⟨153466440440227272, 153466440440230309⟩,
  ⟨9917706323932070, 9917706323935112⟩,
  ⟨605310957604739, 605310957607784⟩,
  ⟨35000491056462, 35000491059512⟩,
  ⟨1922588024389, 1922588027442⟩,
  ⟨100579551691, 100579554749⟩,
  ⟨5022698505, 5022701565⟩,
  ⟨239907157, 239910224⟩,
  ⟨10980562, 10983632⟩,
  ⟨481049, 484126⟩,
  ⟨18850, 21929⟩,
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
    (hl : ∀ m, 0 < m → m ≤ 1539 →
      StageThreeFixed.Contains (logBox m) (Real.log m)) :
    RowPass d :=
  pass_of_replay d (by decide) table hrat hl rfl checked_sum checked_near

end OMA.StageThreeQuadraticNeg3

#print axioms OMA.StageThreeQuadraticNeg3.pass
