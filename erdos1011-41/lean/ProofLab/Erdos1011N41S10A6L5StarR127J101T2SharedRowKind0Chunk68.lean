import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1528 : Erdos1011Row := ⟨[(59, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1530 : Erdos1011Row := ⟨[(804, (1 : Int)), (67, (-1 : Int)), (69, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1531 : Erdos1011Row := ⟨[(67, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1532 : Erdos1011Row := ⟨[(69, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1533 : Erdos1011Row := ⟨[(79, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1536 : Erdos1011Row := ⟨[(7, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1537 : Erdos1011Row := ⟨[(9, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1538 : Erdos1011Row := ⟨[(67, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1539 : Erdos1011Row := ⟨[(69, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1540 : Erdos1011Row := ⟨[(79, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1542 : Erdos1011Row := ⟨[(16, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1543 : Erdos1011Row := ⟨[(17, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk68 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1528,n41SharedS10A6L5StarR127J101T2Kind0Row1530,n41SharedS10A6L5StarR127J101T2Kind0Row1531,n41SharedS10A6L5StarR127J101T2Kind0Row1532,n41SharedS10A6L5StarR127J101T2Kind0Row1533,n41SharedS10A6L5StarR127J101T2Kind0Row1536,n41SharedS10A6L5StarR127J101T2Kind0Row1537,n41SharedS10A6L5StarR127J101T2Kind0Row1538,n41SharedS10A6L5StarR127J101T2Kind0Row1539,n41SharedS10A6L5StarR127J101T2Kind0Row1540,n41SharedS10A6L5StarR127J101T2Kind0Row1542,n41SharedS10A6L5StarR127J101T2Kind0Row1543]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk68_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk68 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1528, 1530, 1531, 1532, 1533, 1536, 1537, 1538, 1539, 1540, 1542, 1543] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk68_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk68, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk68_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1528_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1528 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk68_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1528_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1530_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1530 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1530_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1531_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1531 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1531_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1532_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1532 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1532_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1533_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1533 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1533_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1536_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1536 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1536_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1537_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1537 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1537_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1538_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1538 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1538_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1539_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1539 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1539_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1540_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1540 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1540_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1542_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1542 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1542_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1543_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1543 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1543_sub
end ProofLab.Erdos1011N41
