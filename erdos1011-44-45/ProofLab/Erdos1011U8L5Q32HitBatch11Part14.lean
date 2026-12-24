import ProofLab.Erdos1011U8L5Q32Common
import ProofLab.Erdos1011Pricing8JunctionCommon

/- s=8, ℓ=5 hit 마스크 배치 12/16
(마스크 구간 180224..196607). -/
/- 구간 분할 파트 14 (2026-12-21): 메모리 누적을 피하려 파트별 파일로 분리. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_hitU8L5Q32_mask_180224_part_14 :
    erdos1011CheckHitMaskTriRange
      erdos1011BadDataU8L5Q32 8 32
      erdos1011ExtPairsU8L5Q32 erdos1011TriangleFree8 5
     
      194560 1024 = true := by
  decide +kernel
