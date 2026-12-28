import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row372 : Erdos1011Row := ⟨[(57, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row377 : Erdos1011Row := ⟨[(7, (1 : Int)), (293, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row378 : Erdos1011Row := ⟨[(67, (1 : Int)), (293, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row380 : Erdos1011Row := ⟨[(16, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row382 : Erdos1011Row := ⟨[(67, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row390 : Erdos1011Row := ⟨[(7, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row392 : Erdos1011Row := ⟨[(27, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row393 : Erdos1011Row := ⟨[(67, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row399 : Erdos1011Row := ⟨[(3, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row401 : Erdos1011Row := ⟨[(7, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row404 : Erdos1011Row := ⟨[(67, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row407 : Erdos1011Row := ⟨[(16, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk8 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row372,n41SharedS10A5L5R253J101T4Kind0Row377,n41SharedS10A5L5R253J101T4Kind0Row378,n41SharedS10A5L5R253J101T4Kind0Row380,n41SharedS10A5L5R253J101T4Kind0Row382,n41SharedS10A5L5R253J101T4Kind0Row390,n41SharedS10A5L5R253J101T4Kind0Row392,n41SharedS10A5L5R253J101T4Kind0Row393,n41SharedS10A5L5R253J101T4Kind0Row399,n41SharedS10A5L5R253J101T4Kind0Row401,n41SharedS10A5L5R253J101T4Kind0Row404,n41SharedS10A5L5R253J101T4Kind0Row407]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk8_eq : n41SharedS10A5L5R253J101T4Kind0Chunk8 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [372, 377, 378, 380, 382, 390, 392, 393, 399, 401, 404, 407] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk8_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk8, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row372_sub : n41SharedS10A5L5R253J101T4Kind0Row372 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk8_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row372_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row377_sub : n41SharedS10A5L5R253J101T4Kind0Row377 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row377_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row378_sub : n41SharedS10A5L5R253J101T4Kind0Row378 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row378_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row380_sub : n41SharedS10A5L5R253J101T4Kind0Row380 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row380_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row382_sub : n41SharedS10A5L5R253J101T4Kind0Row382 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row382_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row390_sub : n41SharedS10A5L5R253J101T4Kind0Row390 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row390_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row392_sub : n41SharedS10A5L5R253J101T4Kind0Row392 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row392_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row393_sub : n41SharedS10A5L5R253J101T4Kind0Row393 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row393_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row399_sub : n41SharedS10A5L5R253J101T4Kind0Row399 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row399_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row401_sub : n41SharedS10A5L5R253J101T4Kind0Row401 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row401_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row404_sub : n41SharedS10A5L5R253J101T4Kind0Row404 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row404_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row407_sub : n41SharedS10A5L5R253J101T4Kind0Row407 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row407_sub
end ProofLab.Erdos1011N41
