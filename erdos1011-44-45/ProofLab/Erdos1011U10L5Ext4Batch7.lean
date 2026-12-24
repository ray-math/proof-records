import ProofLab.Erdos1011U10L5Ext4Common

/- s=10, ℓ=5 universe 완전성 배치 8/8
(r 구간 1004..1023). -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L5Ext4_complete_1004 :
    erdos1011CheckUnivRange erdos1011UnivU10L5Ext4 erdos1011CodesU10L5Ext4
      erdos1011PricesU10L5Ext4 10 58 erdos1011ClassesU10L5Ext4
      erdos1011BadU10L5Ext4
      1004 20 = true := by
  decide +kernel
