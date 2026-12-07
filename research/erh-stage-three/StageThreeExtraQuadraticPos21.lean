import StageThreeExtraQuadraticReplay

/-! Kernel checks for one periodic Dirichlet factor. -/
namespace OMA.StageThreeExtraQuadraticPos21
open StageThreeExtraQuadraticReplay StageThreeQuadraticBoxes
open StageThreeExtraQuadraticLogData StageThreeSeriesBoxes StageThreeRationalBoxes
open StageThreeFixed (Box)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private abbrev d : StageThreeExtraQuadraticOrders.Family := .pos21
private def table : Array Box := #[
  ⟨28666783299769361494483865141102, 28666783299769361494483865147342⟩,
  ⟨90456362854273723901152798781304, 90456362854273723901152799094432⟩,
  ⟨141794980520278663171604313486844, 141794980520278663171604314290051⟩,
  ⟨147632481823201954836683781474391, 147632481823201954836683782600301⟩,
  ⟨114861201352761973999425542836772, 114861201352761973999425543924741⟩,
  ⟨71223074355302469515168623214826, 71223074355302469515168624020207⟩,
  ⟨36674459462448293584910922358915, 36674459462448293584910922846133⟩,
  ⟨16137762896025593557420967065341, 16137762896025593557420967319368⟩,
  ⟨6197888509196724405474325095181, 6197888509196724405474325217277⟩,
  ⟨2111629393324321624713862412243, 2111629393324321624713862472691⟩,
  ⟨646461682993872680622638118150, 646461682993872680622638153935⟩,
  ⟨179693988946166468200129190695, 179693988946166468200129217911⟩,
  ⟨45741866551217627197810716908, 45741866551217627197810741364⟩,
  ⟨10740010464007502270329164515, 10740010464007502270329188241⟩,
  ⟨2340223306273353961586285946, 2340223306273353961586309513⟩,
  ⟨475719095780487557450019058, 475719095780487557450042614⟩,
  ⟨90628253419653118515469504, 90628253419653118515493064⟩,
  ⟨16245408774311916347906684, 16245408774311916347930272⟩,
  ⟨2749689764568472797472200, 2749689764568472797495807⟩,
  ⟨440844932613812813985295, 440844932613812814008940⟩,
  ⟨67136348759402441945240, 67136348759402441968902⟩,
  ⟨9736405872183862042951, 9736405872183862066647⟩,
  ⟨1347733744822809699966, 1347733744822809723677⟩,
  ⟨178434804233451742709, 178434804233451766455⟩,
  ⟨22638751396964779139, 22638751396964802907⟩,
  ⟨2757285966766762847, 2757285966766786648⟩,
  ⟨322898766905613825, 322898766905637638⟩,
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

theorem pass (hl : ∀ m, 0 < m → m ≤ 10773 →
    StageThreeFixed.Contains (logBox m) (Real.log m)) : RowPass d :=
  pass_of_replay d table hl rfl checked_sum checked_near

end OMA.StageThreeExtraQuadraticPos21

#print axioms OMA.StageThreeExtraQuadraticPos21.pass
