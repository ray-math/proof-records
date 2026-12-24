import ProofLab.Erdos1011Pricing8JunctionCommon

/- s=8 접합 검사 배치 파일 1/4 (e 구간 0..65536). -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_junction8_batch_0 :
    erdos1011Check8JunctionRange 0 16384 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_junction8_batch_16384 :
    erdos1011Check8JunctionRange 16384 16384 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_junction8_batch_32768 :
    erdos1011Check8JunctionRange 32768 16384 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_junction8_batch_49152 :
    erdos1011Check8JunctionRange 49152 16384 = true := by
  decide +kernel
