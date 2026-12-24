import ProofLab.Erdos1011U9L5ExtBatch3Part0
import ProofLab.Erdos1011U9L5ExtBatch3Part1
import ProofLab.Erdos1011CheckRangeSplit

/- s=9, ℓ=5 universe 완전성 배치 4/4
(r 구간 471..511). -/
/- 구간 분할 조립 (2026-12-21): 파트 파일들의 검사를 합친다. 정리 이름·명제는 원래 그대로. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU9L5Ext_complete_471 :
    erdos1011CheckUnivRange erdos1011UnivU9L5Ext erdos1011CodesU9L5Ext
      erdos1011PricesU9L5Ext 9 44 erdos1011ClassesU9L5Ext
      erdos1011BadU9L5Ext
     
      471 41 = true :=
  (erdos1011_checkUnivRange_append erdos1011_univU9L5Ext_complete_471_part_0 erdos1011_univU9L5Ext_complete_471_part_1)
