import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row1438 : Erdos1011Row := ⟨[(59, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1439 : Erdos1011Row := ⟨[(79, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1442 : Erdos1011Row := ⟨[(7, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1443 : Erdos1011Row := ⟨[(9, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1444 : Erdos1011Row := ⟨[(57, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1445 : Erdos1011Row := ⟨[(59, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1448 : Erdos1011Row := ⟨[(15, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1449 : Erdos1011Row := ⟨[(17, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1450 : Erdos1011Row := ⟨[(19, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1451 : Erdos1011Row := ⟨[(57, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1452 : Erdos1011Row := ⟨[(59, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1453 : Erdos1011Row := ⟨[(79, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk61 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row1438,n41SharedS10A6L5StarR127J101T3Kind0Row1439,n41SharedS10A6L5StarR127J101T3Kind0Row1442,n41SharedS10A6L5StarR127J101T3Kind0Row1443,n41SharedS10A6L5StarR127J101T3Kind0Row1444,n41SharedS10A6L5StarR127J101T3Kind0Row1445,n41SharedS10A6L5StarR127J101T3Kind0Row1448,n41SharedS10A6L5StarR127J101T3Kind0Row1449,n41SharedS10A6L5StarR127J101T3Kind0Row1450,n41SharedS10A6L5StarR127J101T3Kind0Row1451,n41SharedS10A6L5StarR127J101T3Kind0Row1452,n41SharedS10A6L5StarR127J101T3Kind0Row1453]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk61_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk61 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [1438, 1439, 1442, 1443, 1444, 1445, 1448, 1449, 1450, 1451, 1452, 1453] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk61_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk61, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk61_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1438_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1438 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk61_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1438_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1439_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1439 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1439_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1442_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1442 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1442_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1443_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1443 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1443_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1444_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1444 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1444_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1445_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1445 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1445_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1448_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1448 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1448_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1449_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1449 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1449_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1450_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1450 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1450_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1451_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1451 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1451_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1452_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1452 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1452_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1453_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1453 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1453_sub
end ProofLab.Erdos1011N41
