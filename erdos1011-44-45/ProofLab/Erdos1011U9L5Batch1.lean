import ProofLab.Erdos1011U9L5Common

/- s=9, ℓ=5 universe 완전성 배치 2/4
(r 구간 232..366). -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU9L5_complete_232 :
    erdos1011CheckUnivRange erdos1011UnivU9L5 erdos1011CodesU9L5
      erdos1011PricesU9L5 9 47 erdos1011ClassesU9L5
      erdos1011BadU9L5
      232 135 = true := by
  decide +kernel
