import ProofLab.Erdos1011U8L5Q31HitCommon

/- s=8, ℓ=5, e=11 모델 q=31 hit 배치 16/16
(마스크 구간 245760..262143): 두 가격표 중 하나가 hit한다. -/
/- 구간 분할 파트 11 (2026-12-21): 메모리 누적을 피하려 파트별 파일로 분리. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_q31_hit_245760_part_11 :
    erdos1011CheckQ31Range
     
      257024 1024 = true := by
  decide +kernel
