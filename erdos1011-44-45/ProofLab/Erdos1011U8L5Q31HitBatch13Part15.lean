import ProofLab.Erdos1011U8L5Q31HitCommon

/- s=8, ℓ=5, e=11 모델 q=31 hit 배치 14/16
(마스크 구간 212992..229375): 두 가격표 중 하나가 hit한다. -/
/- 구간 분할 파트 15 (2026-12-21): 메모리 누적을 피하려 파트별 파일로 분리. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_q31_hit_212992_part_15 :
    erdos1011CheckQ31Range
     
      228352 1024 = true := by
  decide +kernel
