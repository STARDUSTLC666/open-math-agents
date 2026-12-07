import StageThreeQuadraticReplay

namespace OMA.StageThreeQuadraticNeg7
open StageThreeQuadraticReplay StageThreeQuadraticBoxes
open StageThreeQuadraticLogData StageThreeSeriesBoxes StageThreeRationalBoxes
open StageThreeFixed (Box)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private abbrev d : StageTwoRows.Model := .neg7
private def table : Array Box := #[
  ⟨4471981980846348343746814738539, 4471981980846348343746814741657⟩,
  ⟨8465822494269591027600647310818, 8465822494269591027600647341448⟩,
  ⟨7984159240151807670496222876416, 7984159240151807670496222920664⟩,
  ⟨5047997918527625210726460306858, 5047997918527625210726460346926⟩,
  ⟨2410532032898168017153190274748, 2410532032898168017153190302803⟩,
  ⟨926118208994533478791586603238, 926118208994533478791586621357⟩,
  ⟨297737732914235976295929381032, 297737732914235976295929393804⟩,
  ⟨82284058569906588174884283537, 82284058569906588174884294200⟩,
  ⟨19937421893632546981065480837, 19937421893632546981065490823⟩,
  ⟨4299805986477957516963582613, 4299805986477957516963592520⟩,
  ⟨835323523933941860857021381, 835323523933941860857031295⟩,
  ⟨147611280115162393875250058, 147611280115162393875259971⟩,
  ⟨23919930796969364768414478, 23919930796969364768424425⟩,
  ⟨3578860366113446735927025, 3578860366113446735936987⟩,
  ⟨497294797686658725201712, 497294797686658725211682⟩,
  ⟨64500704004470582826888, 64500704004470582836875⟩,
  ⟨7843593178230869319008, 7843593178230869329005⟩,
  ⟨897749752309932621266, 897749752309932631281⟩,
  ⟨97047401564987627312, 97047401564987637335⟩,
  ⟨9938918846478677647, 9938918846478687686⟩,
  ⟨966992152014614159, 966992152014624208⟩,
  ⟨89602608722773890, 89602608722783957⟩,
  ⟨7925324119505186, 7925324119515259⟩,
  ⟨670516673836665, 670516673846752⟩,
  ⟨54365023459306, 54365023469406⟩,
  ⟨4231568348168, 4231568358287⟩,
  ⟨316701520860, 316701530984⟩,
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
    (hl : ∀ m, 0 < m → m ≤ 3591 →
      StageThreeFixed.Contains (logBox m) (Real.log m)) :
    RowPass d :=
  pass_of_replay d (by decide) table hrat hl rfl checked_sum checked_near

end OMA.StageThreeQuadraticNeg7

#print axioms OMA.StageThreeQuadraticNeg7.pass
