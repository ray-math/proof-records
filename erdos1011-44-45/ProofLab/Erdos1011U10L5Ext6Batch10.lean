import ProofLab.Erdos1011U10L5Ext6Batch10Part0
import ProofLab.Erdos1011U10L5Ext6Batch10Part1
import ProofLab.Erdos1011CheckRangeSplit

/- s=10, ℓ=5 universe 완전성 배치 11/12
(r 구간 974..1005). -/
/- 구간 분할 조립 (2026-12-21): 파트 파일들의 검사를 합친다. 정리 이름·명제는 원래 그대로. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L5Ext6_complete_974 :
    erdos1011CheckUnivRange erdos1011UnivU10L5Ext6 erdos1011CodesU10L5Ext6
      erdos1011PricesU10L5Ext6 10 56 erdos1011ClassesU10L5Ext6
      erdos1011BadU10L5Ext6
     
      974 32 = true :=
  (erdos1011_checkUnivRange_append erdos1011_univU10L5Ext6_complete_974_part_0 erdos1011_univU10L5Ext6_complete_974_part_1)
