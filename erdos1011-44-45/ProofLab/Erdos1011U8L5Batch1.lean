import ProofLab.Erdos1011U8L5Common

/- s=8, ℓ=5 universe 완전성 배치 2/4
(r 구간 119..190). -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU8L5_complete_119 :
    erdos1011CheckUnivRange erdos1011UnivU8L5 erdos1011CodesU8L5
      erdos1011PricesU8L5 8 33 erdos1011ClassesU8L5
      erdos1011BadU8L5
      119 72 = true := by
  decide +kernel
