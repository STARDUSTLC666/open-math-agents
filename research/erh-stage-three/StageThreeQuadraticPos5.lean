import StageThreeQuadraticReplay

namespace OMA.StageThreeQuadraticPos5
open StageThreeQuadraticReplay StageThreeQuadraticBoxes
open StageThreeQuadraticLogData StageThreeSeriesBoxes StageThreeRationalBoxes
open StageThreeFixed (Box)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private abbrev d : StageTwoRows.Model := .pos5
private def table : Array Box := #[
  ⟨1398795795672235628552712078671, 1398795795672235628552712080752⟩,
  ⟨2652688659620041444392170334858, 2652688659620041444392170350572⟩,
  ⟨2331080347188092339638915392711, 2331080347188092339638915412232⟩,
  ⟨1308091770016138804335848788586, 1308091770016138804335848804449⟩,
  ⟨538592984573335089082688973702, 538592984573335089082688984691⟩,
  ⟨175512055372942922841744126397, 175512055372942922841744134375⟩,
  ⟨47399106092987080869016854973, 47399106092987080869016861770⟩,
  ⟨10939140011956497704168815175, 10939140011956497704168821659⟩,
  ⟨2205401408002228998975557015, 2205401408002228998975563456⟩,
  ⟨394857411337485616305620787, 394857411337485616305627290⟩,
  ⟨63593061418308248144085021, 63593061418308248144091558⟩,
  ⟨9308056150740976709188737, 9308056150740976709195343⟩,
  ⟨1248669213297276552396396, 1248669213297276552403022⟩,
  ⟨154608200935941799121485, 154608200935941799128132⟩,
  ⟨17774999968880451222039, 17774999968880451228678⟩,
  ⟨1907261145114829931579, 1907261145114829938233⟩,
  ⟨191855568063962501571, 191855568063962508238⟩,
  ⟨18163745784341151569, 18163745784341158245⟩,
  ⟨1624091074546633170, 1624091074546639853⟩,
  ⟨137572887265148808, 137572887265155502⟩,
  ⟨11070777856044580, 11070777856051280⟩,
  ⟨848464481428623, 848464481435335⟩,
  ⟨62070544397594, 62070544404310⟩,
  ⟨4343423128595, 4343423135326⟩,
  ⟨291269647903, 291269654639⟩,
  ⟨18751216166, 18751222915⟩,
  ⟨1160724547, 1160731297⟩,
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
    (hl : ∀ m, 0 < m → m ≤ 2565 →
      StageThreeFixed.Contains (logBox m) (Real.log m)) :
    RowPass d :=
  pass_of_replay d (by decide) table hrat hl rfl checked_sum checked_near

end OMA.StageThreeQuadraticPos5

#print axioms OMA.StageThreeQuadraticPos5.pass
