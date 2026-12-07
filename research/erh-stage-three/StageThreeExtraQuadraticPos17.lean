import StageThreeExtraQuadraticReplay

/-! Kernel checks for one periodic Dirichlet factor. -/
namespace OMA.StageThreeExtraQuadraticPos17
open StageThreeExtraQuadraticReplay StageThreeQuadraticBoxes
open StageThreeExtraQuadraticLogData StageThreeSeriesBoxes StageThreeRationalBoxes
open StageThreeFixed (Box)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private abbrev d : StageThreeExtraQuadraticOrders.Family := .pos17
private def table : Array Box := #[
  ⟨25792520049749108231715999150831, 25792520049749108231715999159150⟩,
  ⟨72816079795515616817718262002658, 72816079795515616817718262247174⟩,
  ⟨101563045178990826409965705825573, 101563045178990826409965706361987⟩,
  ⟨94223794310272493230930077563174, 94223794310272493230930078238708⟩,
  ⟨65654152906404333707997219350531, 65654152906404333707997219950623⟩,
  ⟨36688384506059023372857140897253, 36688384506059023372857141313264⟩,
  ⟨17128408746549839224553471760699, 17128408746549839224553472002670⟩,
  ⟨6869827661717448139170775283381, 6869827661717448139170775411568⟩,
  ⟨2415546784683352370661321727811, 2415546784683352370661321797310⟩,
  ⟨756158864178157722988079873089, 756158864178157722988079917552⟩,
  ⟨213303765722321137711775016087, 213303765722321137711775051363⟩,
  ⟨54754857229413300165394228668, 54754857229413300165394261034⟩,
  ⟨12894250660497517326378505666, 12894250660497517326378537212⟩,
  ⟨2804595440423916047032402973, 2804595440423916047032434327⟩,
  ⟨566712555652975279191000470, 566712555652975279191031793⟩,
  ⟨106917456463185913722635175, 106917456463185913722666547⟩,
  ⟨18915839811162465124000833, 18915839811162465124032226⟩,
  ⟨3150398010905508154780854, 3150398010905508154812285⟩,
  ⟨495623188393223000193703, 495623188393223000225157⟩,
  ⟨73877127389063584302767, 73877127389063584334269⟩,
  ⟨10462428445262958553298, 10462428445262958584828⟩,
  ⟨1411225660555135451256, 1411225660555135482829⟩,
  ⟨181710648290720743279, 181710648290720774874⟩,
  ⟨22380862682393521649, 22380862682393553288⟩,
  ⟨2641820212437711034, 2641820212437742705⟩,
  ⟨299371924825375783, 299371924825407503⟩,
  ⟨32620695480715252, 32620695480746989⟩,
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

theorem pass (hl : ∀ m, 0 < m → m ≤ 8721 →
    StageThreeFixed.Contains (logBox m) (Real.log m)) : RowPass d :=
  pass_of_replay d table hl rfl checked_sum checked_near

end OMA.StageThreeExtraQuadraticPos17

#print axioms OMA.StageThreeExtraQuadraticPos17.pass
