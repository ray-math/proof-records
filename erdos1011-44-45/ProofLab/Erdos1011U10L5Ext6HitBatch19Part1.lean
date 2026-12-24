import ProofLab.Erdos1011U10L5Ext6Common

/- s=10, ℓ=5 hit 마스크 배치 20/21
(마스크 구간 969..1019). -/
/- 구간 분할 파트 1 (2026-12-21): 메모리 누적을 피하려 파트별 파일로 분리. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_hitU10L5Ext6_mask_969_part_1 :
    erdos1011CheckHitMaskRange erdos1011BadDataU10L5Ext6 10 56
      erdos1011ExtPairsU10L5Ext6 6
      1001 19 = true := by
  decide +kernel
