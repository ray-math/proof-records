import ProofLab.Erdos1011U8L5Q31HitBatch11Part0
import ProofLab.Erdos1011U8L5Q31HitBatch11Part1
import ProofLab.Erdos1011U8L5Q31HitBatch11Part2
import ProofLab.Erdos1011U8L5Q31HitBatch11Part3
import ProofLab.Erdos1011U8L5Q31HitBatch11Part4
import ProofLab.Erdos1011U8L5Q31HitBatch11Part5
import ProofLab.Erdos1011U8L5Q31HitBatch11Part6
import ProofLab.Erdos1011U8L5Q31HitBatch11Part7
import ProofLab.Erdos1011U8L5Q31HitBatch11Part8
import ProofLab.Erdos1011U8L5Q31HitBatch11Part9
import ProofLab.Erdos1011U8L5Q31HitBatch11Part10
import ProofLab.Erdos1011U8L5Q31HitBatch11Part11
import ProofLab.Erdos1011U8L5Q31HitBatch11Part12
import ProofLab.Erdos1011U8L5Q31HitBatch11Part13
import ProofLab.Erdos1011U8L5Q31HitBatch11Part14
import ProofLab.Erdos1011U8L5Q31HitBatch11Part15

/- s=8, ℓ=5, e=11 모델 q=31 hit 배치 12/16
(마스크 구간 180224..196607): 두 가격표 중 하나가 hit한다. -/
/- 구간 분할 조립 (2026-12-21): 파트 파일들의 검사를 합친다. 정리 이름·명제는 원래 그대로. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_q31_hit_180224 :
    erdos1011CheckQ31Range
     
      180224 16384 = true :=
  (erdos1011_checkQ31Range_append erdos1011_q31_hit_180224_part_0 (erdos1011_checkQ31Range_append erdos1011_q31_hit_180224_part_1 (erdos1011_checkQ31Range_append erdos1011_q31_hit_180224_part_2 (erdos1011_checkQ31Range_append erdos1011_q31_hit_180224_part_3 (erdos1011_checkQ31Range_append erdos1011_q31_hit_180224_part_4 (erdos1011_checkQ31Range_append erdos1011_q31_hit_180224_part_5 (erdos1011_checkQ31Range_append erdos1011_q31_hit_180224_part_6 (erdos1011_checkQ31Range_append erdos1011_q31_hit_180224_part_7 (erdos1011_checkQ31Range_append erdos1011_q31_hit_180224_part_8 (erdos1011_checkQ31Range_append erdos1011_q31_hit_180224_part_9 (erdos1011_checkQ31Range_append erdos1011_q31_hit_180224_part_10 (erdos1011_checkQ31Range_append erdos1011_q31_hit_180224_part_11 (erdos1011_checkQ31Range_append erdos1011_q31_hit_180224_part_12 (erdos1011_checkQ31Range_append erdos1011_q31_hit_180224_part_13 (erdos1011_checkQ31Range_append erdos1011_q31_hit_180224_part_14 erdos1011_q31_hit_180224_part_15)))))))))))))))
