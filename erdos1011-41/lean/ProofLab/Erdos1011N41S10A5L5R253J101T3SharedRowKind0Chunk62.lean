import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row1640 : Erdos1011Row := ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1642 : Erdos1011Row := ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1643 : Erdos1011Row := ⟨[(8, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1644 : Erdos1011Row := ⟨[(9, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1648 : Erdos1011Row := ⟨[(878, (1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1649 : Erdos1011Row := ⟨[(13, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1650 : Erdos1011Row := ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1651 : Erdos1011Row := ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1652 : Erdos1011Row := ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1653 : Erdos1011Row := ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1654 : Erdos1011Row := ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1656 : Erdos1011Row := ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk62 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row1640,n41SharedS10A5L5R253J101T3Kind0Row1642,n41SharedS10A5L5R253J101T3Kind0Row1643,n41SharedS10A5L5R253J101T3Kind0Row1644,n41SharedS10A5L5R253J101T3Kind0Row1648,n41SharedS10A5L5R253J101T3Kind0Row1649,n41SharedS10A5L5R253J101T3Kind0Row1650,n41SharedS10A5L5R253J101T3Kind0Row1651,n41SharedS10A5L5R253J101T3Kind0Row1652,n41SharedS10A5L5R253J101T3Kind0Row1653,n41SharedS10A5L5R253J101T3Kind0Row1654,n41SharedS10A5L5R253J101T3Kind0Row1656]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk62_eq : n41SharedS10A5L5R253J101T3Kind0Chunk62 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [1640, 1642, 1643, 1644, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1656] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk62_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk62, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk62_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row1640_sub : n41SharedS10A5L5R253J101T3Kind0Row1640 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk62_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1640_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1642_sub : n41SharedS10A5L5R253J101T3Kind0Row1642 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1642_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1643_sub : n41SharedS10A5L5R253J101T3Kind0Row1643 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1643_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1644_sub : n41SharedS10A5L5R253J101T3Kind0Row1644 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1644_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1648_sub : n41SharedS10A5L5R253J101T3Kind0Row1648 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1648_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1649_sub : n41SharedS10A5L5R253J101T3Kind0Row1649 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1649_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1650_sub : n41SharedS10A5L5R253J101T3Kind0Row1650 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1650_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1651_sub : n41SharedS10A5L5R253J101T3Kind0Row1651 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1651_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1652_sub : n41SharedS10A5L5R253J101T3Kind0Row1652 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1652_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1653_sub : n41SharedS10A5L5R253J101T3Kind0Row1653 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1653_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1654_sub : n41SharedS10A5L5R253J101T3Kind0Row1654 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1654_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1656_sub : n41SharedS10A5L5R253J101T3Kind0Row1656 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1656_sub
end ProofLab.Erdos1011N41
