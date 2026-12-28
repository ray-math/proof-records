import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row1381 : Erdos1011Row := ⟨[(57, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1386 : Erdos1011Row := ⟨[(27, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1388 : Erdos1011Row := ⟨[(57, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1394 : Erdos1011Row := ⟨[(7, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1395 : Erdos1011Row := ⟨[(9, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1397 : Erdos1011Row := ⟨[(27, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1399 : Erdos1011Row := ⟨[(57, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1400 : Erdos1011Row := ⟨[(59, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1406 : Erdos1011Row := ⟨[(57, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1410 : Erdos1011Row := ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1412 : Erdos1011Row := ⟨[(7, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1413 : Erdos1011Row := ⟨[(9, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk37 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row1381,n41SharedS10A5L5R253J101T4Kind0Row1386,n41SharedS10A5L5R253J101T4Kind0Row1388,n41SharedS10A5L5R253J101T4Kind0Row1394,n41SharedS10A5L5R253J101T4Kind0Row1395,n41SharedS10A5L5R253J101T4Kind0Row1397,n41SharedS10A5L5R253J101T4Kind0Row1399,n41SharedS10A5L5R253J101T4Kind0Row1400,n41SharedS10A5L5R253J101T4Kind0Row1406,n41SharedS10A5L5R253J101T4Kind0Row1410,n41SharedS10A5L5R253J101T4Kind0Row1412,n41SharedS10A5L5R253J101T4Kind0Row1413]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk37_eq : n41SharedS10A5L5R253J101T4Kind0Chunk37 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [1381, 1386, 1388, 1394, 1395, 1397, 1399, 1400, 1406, 1410, 1412, 1413] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk37_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk37, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk37_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row1381_sub : n41SharedS10A5L5R253J101T4Kind0Row1381 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk37_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1381_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1386_sub : n41SharedS10A5L5R253J101T4Kind0Row1386 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1386_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1388_sub : n41SharedS10A5L5R253J101T4Kind0Row1388 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1388_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1394_sub : n41SharedS10A5L5R253J101T4Kind0Row1394 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1394_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1395_sub : n41SharedS10A5L5R253J101T4Kind0Row1395 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1395_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1397_sub : n41SharedS10A5L5R253J101T4Kind0Row1397 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1397_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1399_sub : n41SharedS10A5L5R253J101T4Kind0Row1399 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1399_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1400_sub : n41SharedS10A5L5R253J101T4Kind0Row1400 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1400_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1406_sub : n41SharedS10A5L5R253J101T4Kind0Row1406 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1406_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1410_sub : n41SharedS10A5L5R253J101T4Kind0Row1410 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1410_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1412_sub : n41SharedS10A5L5R253J101T4Kind0Row1412 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1412_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1413_sub : n41SharedS10A5L5R253J101T4Kind0Row1413 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1413_sub
end ProofLab.Erdos1011N41
