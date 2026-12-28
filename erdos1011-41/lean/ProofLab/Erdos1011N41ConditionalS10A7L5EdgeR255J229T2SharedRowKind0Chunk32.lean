import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1475 : Erdos1011Row := ⟨[(37, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1476 : Erdos1011Row := ⟨[(39, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1482 : Erdos1011Row := ⟨[(15, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1483 : Erdos1011Row := ⟨[(17, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1485 : Erdos1011Row := ⟨[(35, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1486 : Erdos1011Row := ⟨[(37, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1487 : Erdos1011Row := ⟨[(39, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1492 : Erdos1011Row := ⟨[(45, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1494 : Erdos1011Row := ⟨[(49, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1499 : Erdos1011Row := ⟨[(14, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1500 : Erdos1011Row := ⟨[(15, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1501 : Erdos1011Row := ⟨[(17, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk32 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1475,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1476,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1482,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1483,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1485,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1486,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1487,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1492,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1494,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1499,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1500,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1501]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk32_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk32 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [1475, 1476, 1482, 1483, 1485, 1486, 1487, 1492, 1494, 1499, 1500, 1501] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk32_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk32, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk32_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1475_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1475 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk32_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1475_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1476_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1476 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1476_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1482_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1482 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1482_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1483_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1483 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1483_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1485_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1485 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1485_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1486_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1486 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1486_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1487_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1487 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1487_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1492_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1492 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1492_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1494_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1494 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1494_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1499_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1499 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1499_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1500_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1500 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1500_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1501_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1501 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1501_sub
end ProofLab.Erdos1011N41
