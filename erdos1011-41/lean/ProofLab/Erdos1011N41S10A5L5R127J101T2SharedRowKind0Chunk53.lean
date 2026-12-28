import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row1366 : Erdos1011Row := ⟨[(772, (1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1367 : Erdos1011Row := ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1368 : Erdos1011Row := ⟨[(59, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1369 : Erdos1011Row := ⟨[(79, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1372 : Erdos1011Row := ⟨[(7, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1373 : Erdos1011Row := ⟨[(9, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1374 : Erdos1011Row := ⟨[(57, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1375 : Erdos1011Row := ⟨[(59, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1378 : Erdos1011Row := ⟨[(15, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1382 : Erdos1011Row := ⟨[(59, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1386 : Erdos1011Row := ⟨[(27, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1387 : Erdos1011Row := ⟨[(29, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk53 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row1366,n41SharedS10A5L5R127J101T2Kind0Row1367,n41SharedS10A5L5R127J101T2Kind0Row1368,n41SharedS10A5L5R127J101T2Kind0Row1369,n41SharedS10A5L5R127J101T2Kind0Row1372,n41SharedS10A5L5R127J101T2Kind0Row1373,n41SharedS10A5L5R127J101T2Kind0Row1374,n41SharedS10A5L5R127J101T2Kind0Row1375,n41SharedS10A5L5R127J101T2Kind0Row1378,n41SharedS10A5L5R127J101T2Kind0Row1382,n41SharedS10A5L5R127J101T2Kind0Row1386,n41SharedS10A5L5R127J101T2Kind0Row1387]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk53_eq : n41SharedS10A5L5R127J101T2Kind0Chunk53 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [1366, 1367, 1368, 1369, 1372, 1373, 1374, 1375, 1378, 1382, 1386, 1387] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk53_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk53, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk53_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row1366_sub : n41SharedS10A5L5R127J101T2Kind0Row1366 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk53_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1366_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1367_sub : n41SharedS10A5L5R127J101T2Kind0Row1367 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1367_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1368_sub : n41SharedS10A5L5R127J101T2Kind0Row1368 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1368_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1369_sub : n41SharedS10A5L5R127J101T2Kind0Row1369 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1369_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1372_sub : n41SharedS10A5L5R127J101T2Kind0Row1372 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1372_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1373_sub : n41SharedS10A5L5R127J101T2Kind0Row1373 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1373_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1374_sub : n41SharedS10A5L5R127J101T2Kind0Row1374 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1374_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1375_sub : n41SharedS10A5L5R127J101T2Kind0Row1375 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1375_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1378_sub : n41SharedS10A5L5R127J101T2Kind0Row1378 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1378_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1382_sub : n41SharedS10A5L5R127J101T2Kind0Row1382 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1382_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1386_sub : n41SharedS10A5L5R127J101T2Kind0Row1386 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1386_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1387_sub : n41SharedS10A5L5R127J101T2Kind0Row1387 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1387_sub
end ProofLab.Erdos1011N41
