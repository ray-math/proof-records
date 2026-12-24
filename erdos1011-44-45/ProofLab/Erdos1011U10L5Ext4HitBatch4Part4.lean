import ProofLab.Erdos1011U10L5Ext4Common

/- s=10, ℓ=5 hit 마스크 배치 5/5
(마스크 구간 864..1023). -/
/- 구간 분할 파트 4 (2026-12-21): 메모리 누적을 피하려 파트별 파일로 분리. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_hitU10L5Ext4_mask_864_part_4 :
    erdos1011CheckHitMaskRange erdos1011BadDataU10L5Ext4 10 58
      erdos1011ExtPairsU10L5Ext4 4
     
      992 32 = true := by
  decide +kernel
