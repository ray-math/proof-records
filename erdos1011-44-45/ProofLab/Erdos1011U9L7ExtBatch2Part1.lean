import ProofLab.Erdos1011U9L7ExtCommon

/- s=9, ℓ=7 universe 완전성 배치 3/4
(r 구간 374..458). -/
/- 구간 분할 파트 1 (2026-12-21): 메모리 누적을 피하려 파트별 파일로 분리. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU9L7Ext_complete_374_part_1 :
    erdos1011CheckUnivRange erdos1011UnivU9L7Ext erdos1011CodesU9L7Ext
      erdos1011PricesU9L7Ext 9 40 erdos1011ClassesU9L7Ext
      erdos1011BadU9L7Ext
     
      397 23 = true := by
  decide +kernel
