import ProofLab.Erdos1011U9L9Common

/- s=9, ℓ=9 universe 완전성 배치 2/4
(r 구간 190..317). -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU9L9_complete_190 :
    erdos1011CheckUnivRange erdos1011UnivU9L9 erdos1011CodesU9L9
      erdos1011PricesU9L9 9 39 erdos1011ClassesU9L9
      erdos1011BadU9L9
      190 128 = true := by
  decide +kernel
