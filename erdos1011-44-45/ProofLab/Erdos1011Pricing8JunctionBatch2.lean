import ProofLab.Erdos1011Pricing8JunctionCommon

/- s=8 접합 검사 배치 파일 3/4 (e 구간 131072..196608). -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_junction8_batch_131072 :
    erdos1011Check8JunctionRange 131072 16384 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_junction8_batch_147456 :
    erdos1011Check8JunctionRange 147456 16384 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_junction8_batch_163840 :
    erdos1011Check8JunctionRange 163840 16384 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_junction8_batch_180224 :
    erdos1011Check8JunctionRange 180224 16384 = true := by
  decide +kernel
