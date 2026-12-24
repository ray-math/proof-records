import ProofLab.Erdos1011U8L5Q31ACommon

/- s=8, ℓ=5 universe 완전성 배치 4/4
(r 구간 239..255). -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU8L5Q31A_complete_239 :
    erdos1011CheckUnivRange erdos1011UnivU8L5Q31A erdos1011CodesU8L5Q31A
      erdos1011PricesU8L5Q31A 8 31 erdos1011ClassesU8L5Q31A
      erdos1011BadU8L5Q31A
      239 17 = true := by
  decide +kernel
