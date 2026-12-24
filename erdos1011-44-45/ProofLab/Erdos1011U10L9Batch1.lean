import ProofLab.Erdos1011U10L9Batch1Part0
import ProofLab.Erdos1011U10L9Batch1Part1
import ProofLab.Erdos1011U10L9Batch1Part2
import ProofLab.Erdos1011U10L9Batch1Part3
import ProofLab.Erdos1011U10L9Batch1Part4
import ProofLab.Erdos1011U10L9Batch1Part5
import ProofLab.Erdos1011U10L9Batch1Part6
import ProofLab.Erdos1011U10L9Batch1Part7
import ProofLab.Erdos1011U10L9Batch1Part8
import ProofLab.Erdos1011U10L9Batch1Part9
import ProofLab.Erdos1011U10L9Batch1Part10
import ProofLab.Erdos1011CheckRangeSplit

/- s=10, ℓ=9 universe 완전성 배치 2/5
(r 구간 343..594). -/
/- 구간 분할 조립 (2026-12-21): 파트 파일들의 검사를 합친다. 정리 이름·명제는 원래 그대로. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L9_complete_343 :
    erdos1011CheckUnivRange erdos1011UnivU10L9 erdos1011CodesU10L9
      erdos1011PricesU10L9 10 55 erdos1011ClassesU10L9
      erdos1011BadU10L9
     
      343 252 = true :=
  (erdos1011_checkUnivRange_append erdos1011_univU10L9_complete_343_part_0 (erdos1011_checkUnivRange_append erdos1011_univU10L9_complete_343_part_1 (erdos1011_checkUnivRange_append erdos1011_univU10L9_complete_343_part_2 (erdos1011_checkUnivRange_append erdos1011_univU10L9_complete_343_part_3 (erdos1011_checkUnivRange_append erdos1011_univU10L9_complete_343_part_4 (erdos1011_checkUnivRange_append erdos1011_univU10L9_complete_343_part_5 (erdos1011_checkUnivRange_append erdos1011_univU10L9_complete_343_part_6 (erdos1011_checkUnivRange_append erdos1011_univU10L9_complete_343_part_7 (erdos1011_checkUnivRange_append erdos1011_univU10L9_complete_343_part_8 (erdos1011_checkUnivRange_append erdos1011_univU10L9_complete_343_part_9 erdos1011_univU10L9_complete_343_part_10))))))))))
