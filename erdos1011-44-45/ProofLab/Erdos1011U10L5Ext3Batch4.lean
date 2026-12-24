import ProofLab.Erdos1011U10L5Ext3Batch4Part0
import ProofLab.Erdos1011U10L5Ext3Batch4Part1
import ProofLab.Erdos1011U10L5Ext3Batch4Part2
import ProofLab.Erdos1011U10L5Ext3Batch4Part3
import ProofLab.Erdos1011U10L5Ext3Batch4Part4
import ProofLab.Erdos1011CheckRangeSplit

/- s=10, ℓ=5 universe 완전성 배치 5/8
(r 구간 781..889). -/
/- 구간 분할 조립 (2026-12-21): 파트 파일들의 검사를 합친다. 정리 이름·명제는 원래 그대로. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L5Ext3_complete_781 :
    erdos1011CheckUnivRange erdos1011UnivU10L5Ext3 erdos1011CodesU10L5Ext3
      erdos1011PricesU10L5Ext3 10 59 erdos1011ClassesU10L5Ext3
      erdos1011BadU10L5Ext3
     
      781 109 = true :=
  (erdos1011_checkUnivRange_append erdos1011_univU10L5Ext3_complete_781_part_0 (erdos1011_checkUnivRange_append erdos1011_univU10L5Ext3_complete_781_part_1 (erdos1011_checkUnivRange_append erdos1011_univU10L5Ext3_complete_781_part_2 (erdos1011_checkUnivRange_append erdos1011_univU10L5Ext3_complete_781_part_3 erdos1011_univU10L5Ext3_complete_781_part_4))))
