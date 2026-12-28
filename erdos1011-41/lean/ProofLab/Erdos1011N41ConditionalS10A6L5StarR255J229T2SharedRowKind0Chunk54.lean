import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1474 : Erdos1011Row := ⟨[(37, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1475 : Erdos1011Row := ⟨[(39, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1477 : Erdos1011Row := ⟨[(59, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1478 : Erdos1011Row := ⟨[(79, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1480 : Erdos1011Row := ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1483 : Erdos1011Row := ⟨[(9, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1484 : Erdos1011Row := ⟨[(35, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1485 : Erdos1011Row := ⟨[(37, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1486 : Erdos1011Row := ⟨[(39, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1488 : Erdos1011Row := ⟨[(59, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1489 : Erdos1011Row := ⟨[(79, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1492 : Erdos1011Row := ⟨[(15, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk54 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1474,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1475,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1477,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1478,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1480,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1483,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1484,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1485,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1486,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1488,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1489,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1492]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk54_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk54 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1474, 1475, 1477, 1478, 1480, 1483, 1484, 1485, 1486, 1488, 1489, 1492] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk54_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk54, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk54_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1474_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1474 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk54_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1474_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1475_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1475 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1475_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1477_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1477 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1477_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1478_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1478 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1478_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1480_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1480 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1480_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1483_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1483 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1483_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1484_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1484 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1484_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1485_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1485 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1485_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1486_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1486 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1486_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1488_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1488 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1488_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1489_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1489 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1489_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1492_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1492 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1492_sub
end ProofLab.Erdos1011N41
