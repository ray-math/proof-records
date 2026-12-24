import ProofLab.Erdos1011U9L7ExtBatch2Part0
import ProofLab.Erdos1011U9L7ExtBatch2Part1
import ProofLab.Erdos1011U9L7ExtBatch2Part2
import ProofLab.Erdos1011U9L7ExtBatch2Part3
import ProofLab.Erdos1011CheckRangeSplit

/- s=9, ℓ=7 universe 완전성 배치 3/4
(r 구간 374..458). -/
/- 구간 분할 조립 (2026-12-21): 파트 파일들의 검사를 합친다. 정리 이름·명제는 원래 그대로. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU9L7Ext_complete_374 :
    erdos1011CheckUnivRange erdos1011UnivU9L7Ext erdos1011CodesU9L7Ext
      erdos1011PricesU9L7Ext 9 40 erdos1011ClassesU9L7Ext
      erdos1011BadU9L7Ext
     
      374 85 = true :=
  (erdos1011_checkUnivRange_append erdos1011_univU9L7Ext_complete_374_part_0 (erdos1011_checkUnivRange_append erdos1011_univU9L7Ext_complete_374_part_1 (erdos1011_checkUnivRange_append erdos1011_univU9L7Ext_complete_374_part_2 erdos1011_univU9L7Ext_complete_374_part_3)))
