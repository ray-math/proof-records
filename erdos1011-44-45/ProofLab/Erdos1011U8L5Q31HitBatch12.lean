import ProofLab.Erdos1011U8L5Q31HitBatch12Part0
import ProofLab.Erdos1011U8L5Q31HitBatch12Part1
import ProofLab.Erdos1011U8L5Q31HitBatch12Part2
import ProofLab.Erdos1011U8L5Q31HitBatch12Part3
import ProofLab.Erdos1011U8L5Q31HitBatch12Part4
import ProofLab.Erdos1011U8L5Q31HitBatch12Part5
import ProofLab.Erdos1011U8L5Q31HitBatch12Part6
import ProofLab.Erdos1011U8L5Q31HitBatch12Part7
import ProofLab.Erdos1011U8L5Q31HitBatch12Part8
import ProofLab.Erdos1011U8L5Q31HitBatch12Part9
import ProofLab.Erdos1011U8L5Q31HitBatch12Part10
import ProofLab.Erdos1011U8L5Q31HitBatch12Part11
import ProofLab.Erdos1011U8L5Q31HitBatch12Part12
import ProofLab.Erdos1011U8L5Q31HitBatch12Part13
import ProofLab.Erdos1011U8L5Q31HitBatch12Part14
import ProofLab.Erdos1011U8L5Q31HitBatch12Part15

/- s=8, ℓ=5, e=11 모델 q=31 hit 배치 13/16
(마스크 구간 196608..212991): 두 가격표 중 하나가 hit한다. -/
/- 구간 분할 조립 (2026-12-21): 파트 파일들의 검사를 합친다. 정리 이름·명제는 원래 그대로. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_q31_hit_196608 :
    erdos1011CheckQ31Range
     
      196608 16384 = true :=
  (erdos1011_checkQ31Range_append erdos1011_q31_hit_196608_part_0 (erdos1011_checkQ31Range_append erdos1011_q31_hit_196608_part_1 (erdos1011_checkQ31Range_append erdos1011_q31_hit_196608_part_2 (erdos1011_checkQ31Range_append erdos1011_q31_hit_196608_part_3 (erdos1011_checkQ31Range_append erdos1011_q31_hit_196608_part_4 (erdos1011_checkQ31Range_append erdos1011_q31_hit_196608_part_5 (erdos1011_checkQ31Range_append erdos1011_q31_hit_196608_part_6 (erdos1011_checkQ31Range_append erdos1011_q31_hit_196608_part_7 (erdos1011_checkQ31Range_append erdos1011_q31_hit_196608_part_8 (erdos1011_checkQ31Range_append erdos1011_q31_hit_196608_part_9 (erdos1011_checkQ31Range_append erdos1011_q31_hit_196608_part_10 (erdos1011_checkQ31Range_append erdos1011_q31_hit_196608_part_11 (erdos1011_checkQ31Range_append erdos1011_q31_hit_196608_part_12 (erdos1011_checkQ31Range_append erdos1011_q31_hit_196608_part_13 (erdos1011_checkQ31Range_append erdos1011_q31_hit_196608_part_14 erdos1011_q31_hit_196608_part_15)))))))))))))))
