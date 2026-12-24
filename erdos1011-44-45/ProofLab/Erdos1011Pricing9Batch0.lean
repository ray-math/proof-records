import ProofLab.Erdos1011Pricing9Common

/- s=9 universe 완전성 배치 파일 1/8 (r 구간 0..64). -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ9_complete_0 :
    erdos1011CheckBadCompleteRange erdos1011Univ9 erdos1011Prices9 48
      [] 0 8 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ9_complete_8 :
    erdos1011CheckBadCompleteRange erdos1011Univ9 erdos1011Prices9 48
      [] 8 8 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ9_complete_16 :
    erdos1011CheckBadCompleteRange erdos1011Univ9 erdos1011Prices9 48
      [] 16 8 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ9_complete_24 :
    erdos1011CheckBadCompleteRange erdos1011Univ9 erdos1011Prices9 48
      [] 24 8 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ9_complete_32 :
    erdos1011CheckBadCompleteRange erdos1011Univ9 erdos1011Prices9 48
      [] 32 8 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ9_complete_40 :
    erdos1011CheckBadCompleteRange erdos1011Univ9 erdos1011Prices9 48
      [] 40 8 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ9_complete_48 :
    erdos1011CheckBadCompleteRange erdos1011Univ9 erdos1011Prices9 48
      [] 48 8 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ9_complete_56 :
    erdos1011CheckBadCompleteRange erdos1011Univ9 erdos1011Prices9 48
      [] 56 8 = true := by
  decide +kernel
