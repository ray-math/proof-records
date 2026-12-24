import ProofLab.Erdos1011U10L5Ext6Common

/- s=10, ℓ=5 hit 마스크 배치 21/21
(마스크 구간 1020..1023). -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_hitU10L5Ext6_mask_1020 :
    erdos1011CheckHitMaskRange erdos1011BadDataU10L5Ext6 10 56
      erdos1011ExtPairsU10L5Ext6 6 1020 4 = true := by
  decide +kernel
