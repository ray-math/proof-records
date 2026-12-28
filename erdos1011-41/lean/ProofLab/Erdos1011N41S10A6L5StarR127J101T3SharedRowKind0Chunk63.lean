import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row1476 : Erdos1011Row := ⟨[(57, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1477 : Erdos1011Row := ⟨[(59, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1480 : Erdos1011Row := ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1482 : Erdos1011Row := ⟨[(7, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1483 : Erdos1011Row := ⟨[(9, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1484 : Erdos1011Row := ⟨[(35, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1487 : Erdos1011Row := ⟨[(57, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1488 : Erdos1011Row := ⟨[(59, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1492 : Erdos1011Row := ⟨[(15, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1493 : Erdos1011Row := ⟨[(17, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1494 : Erdos1011Row := ⟨[(19, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1495 : Erdos1011Row := ⟨[(35, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk63 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row1476,n41SharedS10A6L5StarR127J101T3Kind0Row1477,n41SharedS10A6L5StarR127J101T3Kind0Row1480,n41SharedS10A6L5StarR127J101T3Kind0Row1482,n41SharedS10A6L5StarR127J101T3Kind0Row1483,n41SharedS10A6L5StarR127J101T3Kind0Row1484,n41SharedS10A6L5StarR127J101T3Kind0Row1487,n41SharedS10A6L5StarR127J101T3Kind0Row1488,n41SharedS10A6L5StarR127J101T3Kind0Row1492,n41SharedS10A6L5StarR127J101T3Kind0Row1493,n41SharedS10A6L5StarR127J101T3Kind0Row1494,n41SharedS10A6L5StarR127J101T3Kind0Row1495]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk63_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk63 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [1476, 1477, 1480, 1482, 1483, 1484, 1487, 1488, 1492, 1493, 1494, 1495] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk63_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk63, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk63_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1476_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1476 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk63_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1476_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1477_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1477 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1477_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1480_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1480 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1480_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1482_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1482 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1482_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1483_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1483 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1483_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1484_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1484 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1484_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1487_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1487 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1487_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1488_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1488 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1488_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1492_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1492 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1492_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1493_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1493 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1493_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1494_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1494 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1494_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1495_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1495 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1495_sub
end ProofLab.Erdos1011N41
