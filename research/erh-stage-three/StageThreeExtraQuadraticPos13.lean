import StageThreeExtraQuadraticReplay

/-! Kernel checks for one periodic Dirichlet factor. -/
namespace OMA.StageThreeExtraQuadraticPos13
open StageThreeExtraQuadraticReplay StageThreeQuadraticBoxes
open StageThreeExtraQuadraticLogData StageThreeSeriesBoxes StageThreeRationalBoxes
open StageThreeFixed (Box)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private abbrev d : StageThreeExtraQuadraticOrders.Family := .pos13
private def table : Array Box := #[
  ⟨11277452241945916563310579086068, 11277452241945916563310579092310⟩,
  ⟨30267822183739784322312922555411, 30267822183739784322312922678898⟩,
  ⟨39942036750842757436864703801212, 39942036750842757436864704040683⟩,
  ⟨34889255868291425897739308607649, 34889255868291425897739308880664⟩,
  ⟨22763012622667178362143171262285, 22763012622667178362143171484925⟩,
  ⟨11841668033583192950247082088883, 11841668033583192950247082233542⟩,
  ⟨5118494413197176972887524715475, 5118494413197176972887524798032⟩,
  ⟨1891649897586209411756575752945, 1891649897586209411756575799826⟩,
  ⟨610467943134533869401823255097, 610467943134533869401823285681⟩,
  ⟨174837167384985313002334786836, 174837167384985313002334811276⟩,
  ⟨45009853230207740394956536246, 45009853230207740394956558580⟩,
  ⟨10523943684642104967588550918, 10523943684642104967588572698⟩,
  ⟨2253991921766547348844101535, 2253991921766547348844123250⟩,
  ⟨445383215136530842547982634, 445383215136530842548004328⟩,
  ⟨81688284671082510442169732, 81688284671082510442191452⟩,
  ⟨13979646141697968418527343, 13979646141697968418549098⟩,
  ⟨2242388082740090489400068, 2242388082740090489421838⟩,
  ⟨338476089902539690266451, 338476089902539690288258⟩,
  ⟨48247119776369899068971, 48247119776369899090791⟩,
  ⟨6514736650576134177826, 6514736650576134199684⟩,
  ⟨835639519940104829186, 835639519940104851056⟩,
  ⟨102077973791060904107, 102077973791060926015⟩,
  ⟨11902201271125966009, 11902201271125987935⟩,
  ⟨1327415340494806202, 1327415340494828160⟩,
  ⟨141871531951364481, 141871531951386460⟩,
  ⟨14556242585098438, 14556242585120451⟩,
  ⟨1436037753647628, 1436037753669650⟩,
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

theorem pass (hl : ∀ m, 0 < m → m ≤ 6669 →
    StageThreeFixed.Contains (logBox m) (Real.log m)) : RowPass d :=
  pass_of_replay d table hl rfl checked_sum checked_near

end OMA.StageThreeExtraQuadraticPos13

#print axioms OMA.StageThreeExtraQuadraticPos13.pass
