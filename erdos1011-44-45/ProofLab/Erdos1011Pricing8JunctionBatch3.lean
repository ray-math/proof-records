import ProofLab.Erdos1011Pricing8JunctionCommon

/- s=8 접합 검사 배치 파일 4/4 (e 구간 196608..262144). -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_junction8_batch_196608 :
    erdos1011Check8JunctionRange 196608 16384 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_junction8_batch_212992 :
    erdos1011Check8JunctionRange 212992 16384 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_junction8_batch_229376 :
    erdos1011Check8JunctionRange 229376 16384 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_junction8_batch_245760 :
    erdos1011Check8JunctionRange 245760 16384 = true := by
  decide +kernel
