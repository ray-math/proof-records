import ProofLab.Erdos1011U10L7Q58Common

/- s=10, ℓ=7 hit 배정 배치 1/3
(코드 구간 0..8191). -/
/- 구간 분할 파트 15 (2026-12-21): 메모리 누적을 피하려 파트별 파일로 분리. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_hitU10L7Q58_assign_0_part_15 :
    erdos1011CheckAssignRange
      erdos1011BadDataU10L7Q58 10 58
      erdos1011OptsU10L7Q58 7 3 9
     
      7680 512 = true := by
  decide +kernel
