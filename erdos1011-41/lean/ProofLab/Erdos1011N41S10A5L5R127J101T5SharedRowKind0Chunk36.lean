import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row1388 : Erdos1011Row := ⟨[(57, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1389 : Erdos1011Row := ⟨[(59, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1394 : Erdos1011Row := ⟨[(7, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1395 : Erdos1011Row := ⟨[(9, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1397 : Erdos1011Row := ⟨[(27, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1398 : Erdos1011Row := ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1399 : Erdos1011Row := ⟨[(57, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1400 : Erdos1011Row := ⟨[(59, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1403 : Erdos1011Row := ⟨[(35, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1407 : Erdos1011Row := ⟨[(59, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1410 : Erdos1011Row := ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1412 : Erdos1011Row := ⟨[(7, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk36 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row1388,n41SharedS10A5L5R127J101T5Kind0Row1389,n41SharedS10A5L5R127J101T5Kind0Row1394,n41SharedS10A5L5R127J101T5Kind0Row1395,n41SharedS10A5L5R127J101T5Kind0Row1397,n41SharedS10A5L5R127J101T5Kind0Row1398,n41SharedS10A5L5R127J101T5Kind0Row1399,n41SharedS10A5L5R127J101T5Kind0Row1400,n41SharedS10A5L5R127J101T5Kind0Row1403,n41SharedS10A5L5R127J101T5Kind0Row1407,n41SharedS10A5L5R127J101T5Kind0Row1410,n41SharedS10A5L5R127J101T5Kind0Row1412]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk36_eq : n41SharedS10A5L5R127J101T5Kind0Chunk36 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [1388, 1389, 1394, 1395, 1397, 1398, 1399, 1400, 1403, 1407, 1410, 1412] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk36_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk36, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk36_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row1388_sub : n41SharedS10A5L5R127J101T5Kind0Row1388 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk36_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1388_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1389_sub : n41SharedS10A5L5R127J101T5Kind0Row1389 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1389_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1394_sub : n41SharedS10A5L5R127J101T5Kind0Row1394 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1394_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1395_sub : n41SharedS10A5L5R127J101T5Kind0Row1395 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1395_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1397_sub : n41SharedS10A5L5R127J101T5Kind0Row1397 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1397_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1398_sub : n41SharedS10A5L5R127J101T5Kind0Row1398 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1398_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1399_sub : n41SharedS10A5L5R127J101T5Kind0Row1399 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1399_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1400_sub : n41SharedS10A5L5R127J101T5Kind0Row1400 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1400_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1403_sub : n41SharedS10A5L5R127J101T5Kind0Row1403 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1403_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1407_sub : n41SharedS10A5L5R127J101T5Kind0Row1407 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1407_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1410_sub : n41SharedS10A5L5R127J101T5Kind0Row1410 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1410_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1412_sub : n41SharedS10A5L5R127J101T5Kind0Row1412 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1412_sub
end ProofLab.Erdos1011N41
