import ProofLab.Erdos1011Pricing8JunctionCommon

/- s=8 접합 검사 배치 파일 2/4 (e 구간 65536..131072). -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_junction8_batch_65536 :
    erdos1011Check8JunctionRange 65536 16384 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_junction8_batch_81920 :
    erdos1011Check8JunctionRange 81920 16384 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_junction8_batch_98304 :
    erdos1011Check8JunctionRange 98304 16384 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_junction8_batch_114688 :
    erdos1011Check8JunctionRange 114688 16384 = true := by
  decide +kernel
