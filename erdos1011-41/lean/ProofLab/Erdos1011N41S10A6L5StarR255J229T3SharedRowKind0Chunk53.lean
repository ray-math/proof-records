import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row1511 : Erdos1011Row := ⟨[(17, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1513 : Erdos1011Row := ⟨[(45, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1514 : Erdos1011Row := ⟨[(47, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1517 : Erdos1011Row := ⟨[(59, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1518 : Erdos1011Row := ⟨[(79, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1523 : Erdos1011Row := ⟨[(29, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1524 : Erdos1011Row := ⟨[(45, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1525 : Erdos1011Row := ⟨[(47, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1528 : Erdos1011Row := ⟨[(59, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1529 : Erdos1011Row := ⟨[(79, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1532 : Erdos1011Row := ⟨[(69, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1537 : Erdos1011Row := ⟨[(9, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk53 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row1511,n41SharedS10A6L5StarR255J229T3Kind0Row1513,n41SharedS10A6L5StarR255J229T3Kind0Row1514,n41SharedS10A6L5StarR255J229T3Kind0Row1517,n41SharedS10A6L5StarR255J229T3Kind0Row1518,n41SharedS10A6L5StarR255J229T3Kind0Row1523,n41SharedS10A6L5StarR255J229T3Kind0Row1524,n41SharedS10A6L5StarR255J229T3Kind0Row1525,n41SharedS10A6L5StarR255J229T3Kind0Row1528,n41SharedS10A6L5StarR255J229T3Kind0Row1529,n41SharedS10A6L5StarR255J229T3Kind0Row1532,n41SharedS10A6L5StarR255J229T3Kind0Row1537]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk53_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk53 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [1511, 1513, 1514, 1517, 1518, 1523, 1524, 1525, 1528, 1529, 1532, 1537] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk53_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk53, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk53_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1511_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1511 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk53_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1511_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1513_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1513 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1513_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1514_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1514 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1514_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1517_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1517 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1517_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1518_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1518 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1518_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1523_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1523 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1523_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1524_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1524 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1524_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1525_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1525 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1525_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1528_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1528 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1528_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1529_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1529 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1529_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1532_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1532 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1532_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1537_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1537 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1537_sub
end ProofLab.Erdos1011N41
