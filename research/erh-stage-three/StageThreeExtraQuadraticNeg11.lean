import StageThreeExtraQuadraticReplay

/-! Kernel checks for one periodic Dirichlet factor. -/
namespace OMA.StageThreeExtraQuadraticNeg11
open StageThreeExtraQuadraticReplay StageThreeQuadraticBoxes
open StageThreeExtraQuadraticLogData StageThreeSeriesBoxes StageThreeRationalBoxes
open StageThreeFixed (Box)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private abbrev d : StageThreeExtraQuadraticOrders.Family := .neg11
private def table : Array Box := #[
  ⟨8719394558011188752563604434432, 8719394558011188752563604439636⟩,
  ⟨20905598660022994865441818176945, 20905598660022994865441818265784⟩,
  ⟨25328268884279587228273487899482, 25328268884279587228273488059725⟩,
  ⟨20561224227897004733035519923772, 20561224227897004733035520095433⟩,
  ⟨12519592530030144055125497762405, 12519592530030144055125497895375⟩,
  ⟨6084724487473019523833121296252, 6084724487473019523833121379999⟩,
  ⟨2457539906982844835459216262724, 2457539906982844835459216311067⟩,
  ⟨848618699359509951603960943248, 848618699359509951603960972885⟩,
  ⟨255880074558443775902443507035, 255880074558443775902443528781⟩,
  ⟨68472468176487016391188845290, 68472468176487016391188864352⟩,
  ⟨16470973978370580024402914661, 16470973978370580024402932864⟩,
  ⟨3598716221276770706915806944, 3598716221276770706915824987⟩,
  ⟨720292094047242157060663938, 720292094047242157060681981⟩,
  ⟨133016598048260934811298466, 133016598048260934811316561⟩,
  ⟨22802003573549166713407294, 22802003573549166713425391⟩,
  ⟨3647309578012396872324899, 3647309578012396872343026⟩,
  ⟨546850743727071532654059, 546850743727071532672206⟩,
  ⟨77158298194057634846125, 77158298194057634864297⟩,
  ⟨10280985880766191858630, 10280985880766191876819⟩,
  ⟨1297712829836324493374, 1297712829836324511589⟩,
  ⟨155606115727130474726, 155606115727130492959⟩,
  ⟨17769353421599785803, 17769353421599804067⟩,
  ⟨1936882954838132557, 1936882954838150833⟩,
  ⟨201940292682867360, 201940292682885663⟩,
  ⟨20176888983490300, 20176888983508626⟩,
  ⟨1935321499411516, 1935321499429865⟩,
  ⟨178490941841721, 178490941860079⟩,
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

theorem pass (hl : ∀ m, 0 < m → m ≤ 5643 →
    StageThreeFixed.Contains (logBox m) (Real.log m)) : RowPass d :=
  pass_of_replay d table hl rfl checked_sum checked_near

end OMA.StageThreeExtraQuadraticNeg11

#print axioms OMA.StageThreeExtraQuadraticNeg11.pass
