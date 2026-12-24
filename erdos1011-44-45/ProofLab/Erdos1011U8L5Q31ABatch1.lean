import ProofLab.Erdos1011U8L5Q31ABatch1Part0
import ProofLab.Erdos1011U8L5Q31ABatch1Part1
import ProofLab.Erdos1011U8L5Q31ABatch1Part2
import ProofLab.Erdos1011U8L5Q31ABatch1Part3
import ProofLab.Erdos1011CheckRangeSplit

/- s=8, ℓ=5 universe 완전성 배치 2/4
(r 구간 126..205). -/
/- 구간 분할 조립 (2026-12-21): 파트 파일들의 검사를 합친다. 정리 이름·명제는 원래 그대로. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU8L5Q31A_complete_126 :
    erdos1011CheckUnivRange erdos1011UnivU8L5Q31A erdos1011CodesU8L5Q31A
      erdos1011PricesU8L5Q31A 8 31 erdos1011ClassesU8L5Q31A
      erdos1011BadU8L5Q31A
     
      126 80 = true :=
  (erdos1011_checkUnivRange_append erdos1011_univU8L5Q31A_complete_126_part_0 (erdos1011_checkUnivRange_append erdos1011_univU8L5Q31A_complete_126_part_1 (erdos1011_checkUnivRange_append erdos1011_univU8L5Q31A_complete_126_part_2 erdos1011_univU8L5Q31A_complete_126_part_3)))
