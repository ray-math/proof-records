import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row2389 : Erdos1011Row := ⟨[(4, (1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk84 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row2389]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk84_eq : n41SharedS10A5L5R253J101T3Kind0Chunk84 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [2389] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk84_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk84, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk84_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row2389_sub : n41SharedS10A5L5R253J101T3Kind0Row2389 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk84_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row2389_sub
end ProofLab.Erdos1011N41
