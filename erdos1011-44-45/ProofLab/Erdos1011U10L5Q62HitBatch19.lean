import ProofLab.Erdos1011U10L5Q62HitBatch19Part0
import ProofLab.Erdos1011U10L5Q62HitBatch19Part1
import ProofLab.Erdos1011U10L5Q62HitBatch19Part2
import ProofLab.Erdos1011U10L5Q62HitBatch19Part3
import ProofLab.Erdos1011U10L5Q62HitBatch19Part4
import ProofLab.Erdos1011U10L5Q62HitBatch19Part5
import ProofLab.Erdos1011U10L5Q62HitBatch19Part6
import ProofLab.Erdos1011U10L5Q62HitBatch19Part7
import ProofLab.Erdos1011U10L5Q62HitBatch19Part8
import ProofLab.Erdos1011U10L5Q62HitBatch19Part9
import ProofLab.Erdos1011U10L5Q62HitBatch19Part10
import ProofLab.Erdos1011CheckRangeSplit

/- s=10, ℓ=5 hit 배정 배치 20/20
(코드 구간 155648..161050). -/
/- 구간 분할 조립 (2026-12-21): 파트 파일들의 검사를 합친다. 정리 이름·명제는 원래 그대로. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_hitU10L5Q62_assign_155648 :
    erdos1011CheckAssignRange
      erdos1011BadDataU10L5Q62 10 62
      erdos1011OptsU10L5Q62 5 5 10
     
      155648 5403 = true :=
  (erdos1011_checkAssignRange_append erdos1011_hitU10L5Q62_assign_155648_part_0 (erdos1011_checkAssignRange_append erdos1011_hitU10L5Q62_assign_155648_part_1 (erdos1011_checkAssignRange_append erdos1011_hitU10L5Q62_assign_155648_part_2 (erdos1011_checkAssignRange_append erdos1011_hitU10L5Q62_assign_155648_part_3 (erdos1011_checkAssignRange_append erdos1011_hitU10L5Q62_assign_155648_part_4 (erdos1011_checkAssignRange_append erdos1011_hitU10L5Q62_assign_155648_part_5 (erdos1011_checkAssignRange_append erdos1011_hitU10L5Q62_assign_155648_part_6 (erdos1011_checkAssignRange_append erdos1011_hitU10L5Q62_assign_155648_part_7 (erdos1011_checkAssignRange_append erdos1011_hitU10L5Q62_assign_155648_part_8 (erdos1011_checkAssignRange_append erdos1011_hitU10L5Q62_assign_155648_part_9 erdos1011_hitU10L5Q62_assign_155648_part_10))))))))))
