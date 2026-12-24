import ProofLab.Erdos1011U10L5Ext6Common

/- s=10, ℓ=5 universe 완전성 배치 10/12
(r 구간 935..973). -/
/- 구간 분할 파트 1 (2026-12-21): 메모리 누적을 피하려 파트별 파일로 분리. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L5Ext6_complete_935_part_1 :
    erdos1011CheckUnivRange erdos1011UnivU10L5Ext6 erdos1011CodesU10L5Ext6
      erdos1011PricesU10L5Ext6 10 56 erdos1011ClassesU10L5Ext6
      erdos1011BadU10L5Ext6
     
      958 16 = true := by
  decide +kernel
