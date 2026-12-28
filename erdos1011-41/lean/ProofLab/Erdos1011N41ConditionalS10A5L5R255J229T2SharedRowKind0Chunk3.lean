import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row92 : Erdos1011Row := ⟨[(35, (1 : Int)), (38, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row95 : Erdos1011Row := ⟨[(36, (1 : Int)), (38, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row102 : Erdos1011Row := ⟨[(45, (1 : Int)), (48, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row103 : Erdos1011Row := ⟨[(45, (1 : Int)), (49, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row105 : Erdos1011Row := ⟨[(46, (1 : Int)), (48, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row106 : Erdos1011Row := ⟨[(46, (1 : Int)), (49, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row108 : Erdos1011Row := ⟨[(47, (1 : Int)), (49, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row113 : Erdos1011Row := ⟨[(57, (1 : Int)), (58, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row115 : Erdos1011Row := ⟨[(58, (1 : Int)), (59, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row119 : Erdos1011Row := ⟨[(78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row120 : Erdos1011Row := ⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (-1 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row124 : Erdos1011Row := ⟨[(24, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (45, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (-1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk3 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row92,n41SharedConditionalS10A5L5R255J229T2Kind0Row95,n41SharedConditionalS10A5L5R255J229T2Kind0Row102,n41SharedConditionalS10A5L5R255J229T2Kind0Row103,n41SharedConditionalS10A5L5R255J229T2Kind0Row105,n41SharedConditionalS10A5L5R255J229T2Kind0Row106,n41SharedConditionalS10A5L5R255J229T2Kind0Row108,n41SharedConditionalS10A5L5R255J229T2Kind0Row113,n41SharedConditionalS10A5L5R255J229T2Kind0Row115,n41SharedConditionalS10A5L5R255J229T2Kind0Row119,n41SharedConditionalS10A5L5R255J229T2Kind0Row120,n41SharedConditionalS10A5L5R255J229T2Kind0Row124]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk3_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [92, 95, 102, 103, 105, 106, 108, 113, 115, 119, 120, 124] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk3_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk3, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk3_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row92_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row92 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row92_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row95_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row95 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row95_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row102_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row102 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row102_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row103_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row103 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row103_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row105_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row105 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row105_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row106_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row106 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row106_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row108_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row108 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row108_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row113_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row113 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row113_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row115_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row115 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row115_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row119_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row119 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row119_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row120_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row120 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row120_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row124_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row124 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row124_sub
end ProofLab.Erdos1011N41
