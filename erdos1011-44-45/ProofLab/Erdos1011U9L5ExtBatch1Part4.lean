import ProofLab.Erdos1011U9L5ExtCommon

/- s=9, ℓ=5 universe 완전성 배치 2/4
(r 구간 244..378). -/
/- 구간 분할 파트 4 (2026-12-21): 메모리 누적을 피하려 파트별 파일로 분리. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU9L5Ext_complete_244_part_4 :
    erdos1011CheckUnivRange erdos1011UnivU9L5Ext erdos1011CodesU9L5Ext
      erdos1011PricesU9L5Ext 9 44 erdos1011ClassesU9L5Ext
      erdos1011BadU9L5Ext
     
      336 23 = true := by
  decide +kernel
