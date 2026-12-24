import ProofLab.Erdos1011Pricing9Common

/- s=9 universe 완전성 배치 파일 2/8 (r 구간 64..128). -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ9_complete_64 :
    erdos1011CheckBadCompleteRange erdos1011Univ9 erdos1011Prices9 48
      [] 64 8 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ9_complete_72 :
    erdos1011CheckBadCompleteRange erdos1011Univ9 erdos1011Prices9 48
      [] 72 8 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ9_complete_80 :
    erdos1011CheckBadCompleteRange erdos1011Univ9 erdos1011Prices9 48
      [] 80 8 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ9_complete_88 :
    erdos1011CheckBadCompleteRange erdos1011Univ9 erdos1011Prices9 48
      [] 88 8 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ9_complete_96 :
    erdos1011CheckBadCompleteRange erdos1011Univ9 erdos1011Prices9 48
      [] 96 8 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ9_complete_104 :
    erdos1011CheckBadCompleteRange erdos1011Univ9 erdos1011Prices9 48
      [] 104 8 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ9_complete_112 :
    erdos1011CheckBadCompleteRange erdos1011Univ9 erdos1011Prices9 48
      [] 112 8 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ9_complete_120 :
    erdos1011CheckBadCompleteRange erdos1011Univ9 erdos1011Prices9 48
      [] 120 8 = true := by
  decide +kernel
