import ProofLab.Erdos1011U10L5Q57Common

/- s=10, ℓ=5 hit 배정 배치 18/20
(코드 구간 139264..147455). -/
/- 구간 분할 파트 11 (2026-12-21): 메모리 누적을 피하려 파트별 파일로 분리. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_hitU10L5Q57_assign_139264_part_11 :
    erdos1011CheckAssignDisjointRange
      erdos1011BadDataU10L5Q57 10 57
      erdos1011OptsU10L5Q57 5 5 10
     
      144896 512 = true := by
  decide +kernel
