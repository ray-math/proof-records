import ProofLab.Erdos1011U10L7ExtCommon

/- s=10, ℓ=7 universe 완전성 배치 6/6
(r 구간 952..1023). -/
/- 구간 분할 파트 1 (2026-12-21): 메모리 누적을 피하려 파트별 파일로 분리. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L7Ext_complete_952_part_1 :
    erdos1011CheckUnivRange erdos1011UnivU10L7Ext erdos1011CodesU10L7Ext
      erdos1011PricesU10L7Ext 10 56 erdos1011ClassesU10L7Ext
      erdos1011BadU10L7Ext
     
      975 23 = true := by
  decide +kernel
