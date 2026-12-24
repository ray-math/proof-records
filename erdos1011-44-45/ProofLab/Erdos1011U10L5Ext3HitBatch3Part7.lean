import ProofLab.Erdos1011U10L5Ext3Common

/- s=10, ℓ=5 hit 마스크 배치 4/4
(마스크 구간 768..1023). -/
/- 구간 분할 파트 7 (2026-12-21): 메모리 누적을 피하려 파트별 파일로 분리. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_hitU10L5Ext3_mask_768_part_7 :
    erdos1011CheckHitMaskRange erdos1011BadDataU10L5Ext3 10 59
      erdos1011ExtPairsU10L5Ext3 3
     
      992 32 = true := by
  decide +kernel
