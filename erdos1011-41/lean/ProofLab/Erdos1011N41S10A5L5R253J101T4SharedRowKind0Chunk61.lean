import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row2387 : Erdos1011Row := ⟨[(26, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row2388 : Erdos1011Row := ⟨[(56, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row2389 : Erdos1011Row := ⟨[(4, (1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk61 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row2387,n41SharedS10A5L5R253J101T4Kind0Row2388,n41SharedS10A5L5R253J101T4Kind0Row2389]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk61_eq : n41SharedS10A5L5R253J101T4Kind0Chunk61 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [2387, 2388, 2389] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk61_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk61, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk61_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row2387_sub : n41SharedS10A5L5R253J101T4Kind0Row2387 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk61_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row2387_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row2388_sub : n41SharedS10A5L5R253J101T4Kind0Row2388 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row2388_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row2389_sub : n41SharedS10A5L5R253J101T4Kind0Row2389 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row2389_sub
end ProofLab.Erdos1011N41
