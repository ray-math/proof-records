import ProofLab.Erdos1011Pricing10Common

/- s=10 universe 완전성 배치 파일 1/40 (r 구간 0..119). -/


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ10_complete_0 :
    erdos1011Check10Range 0 53 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ10_complete_53 :
    erdos1011Check10Range 53 30 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ10_complete_83 :
    erdos1011Check10Range 83 23 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ10_complete_106 :
    erdos1011Check10Range 106 13 = true := by
  decide +kernel
