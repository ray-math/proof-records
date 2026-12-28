import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row1488 : Erdos1011Row := ⟨[(7, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1489 : Erdos1011Row := ⟨[(9, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1492 : Erdos1011Row := ⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1493 : Erdos1011Row := ⟨[(67, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1494 : Erdos1011Row := ⟨[(69, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1497 : Erdos1011Row := ⟨[(36, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1500 : Erdos1011Row := ⟨[(67, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1501 : Erdos1011Row := ⟨[(69, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1504 : Erdos1011Row := ⟨[(3, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1506 : Erdos1011Row := ⟨[(7, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1507 : Erdos1011Row := ⟨[(9, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1508 : Erdos1011Row := ⟨[(36, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk55 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row1488,n41SharedS10A5L5R253J101T3Kind0Row1489,n41SharedS10A5L5R253J101T3Kind0Row1492,n41SharedS10A5L5R253J101T3Kind0Row1493,n41SharedS10A5L5R253J101T3Kind0Row1494,n41SharedS10A5L5R253J101T3Kind0Row1497,n41SharedS10A5L5R253J101T3Kind0Row1500,n41SharedS10A5L5R253J101T3Kind0Row1501,n41SharedS10A5L5R253J101T3Kind0Row1504,n41SharedS10A5L5R253J101T3Kind0Row1506,n41SharedS10A5L5R253J101T3Kind0Row1507,n41SharedS10A5L5R253J101T3Kind0Row1508]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk55_eq : n41SharedS10A5L5R253J101T3Kind0Chunk55 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [1488, 1489, 1492, 1493, 1494, 1497, 1500, 1501, 1504, 1506, 1507, 1508] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk55_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk55, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk55_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row1488_sub : n41SharedS10A5L5R253J101T3Kind0Row1488 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk55_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1488_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1489_sub : n41SharedS10A5L5R253J101T3Kind0Row1489 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1489_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1492_sub : n41SharedS10A5L5R253J101T3Kind0Row1492 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1492_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1493_sub : n41SharedS10A5L5R253J101T3Kind0Row1493 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1493_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1494_sub : n41SharedS10A5L5R253J101T3Kind0Row1494 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1494_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1497_sub : n41SharedS10A5L5R253J101T3Kind0Row1497 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1497_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1500_sub : n41SharedS10A5L5R253J101T3Kind0Row1500 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1500_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1501_sub : n41SharedS10A5L5R253J101T3Kind0Row1501 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1501_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1504_sub : n41SharedS10A5L5R253J101T3Kind0Row1504 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1504_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1506_sub : n41SharedS10A5L5R253J101T3Kind0Row1506 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1506_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1507_sub : n41SharedS10A5L5R253J101T3Kind0Row1507 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1507_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1508_sub : n41SharedS10A5L5R253J101T3Kind0Row1508 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1508_sub
end ProofLab.Erdos1011N41
