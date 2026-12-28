import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row92 : Erdos1011Row := ⟨[(35, (1 : Int)), (38, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row93 : Erdos1011Row := ⟨[(35, (1 : Int)), (39, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row95 : Erdos1011Row := ⟨[(36, (1 : Int)), (38, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row96 : Erdos1011Row := ⟨[(36, (1 : Int)), (39, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row97 : Erdos1011Row := ⟨[(37, (1 : Int)), (38, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row98 : Erdos1011Row := ⟨[(37, (1 : Int)), (39, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row102 : Erdos1011Row := ⟨[(45, (1 : Int)), (48, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row103 : Erdos1011Row := ⟨[(45, (1 : Int)), (49, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row105 : Erdos1011Row := ⟨[(46, (1 : Int)), (48, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row106 : Erdos1011Row := ⟨[(46, (1 : Int)), (49, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row107 : Erdos1011Row := ⟨[(47, (1 : Int)), (48, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row108 : Erdos1011Row := ⟨[(47, (1 : Int)), (49, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk3 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row92,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row93,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row95,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row96,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row97,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row98,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row102,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row103,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row105,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row106,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row107,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row108]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk3_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk3 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [92, 93, 95, 96, 97, 98, 102, 103, 105, 106, 107, 108] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk3_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk3, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk3_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row92_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row92 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row92_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row93_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row93 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row93_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row95_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row95 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row95_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row96_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row96 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row96_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row97_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row97 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row97_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row98_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row98 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row98_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row102_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row102 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row102_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row103_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row103 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row103_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row105_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row105 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row105_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row106_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row106 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row106_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row107_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row107 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row107_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row108_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row108 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row108_sub
end ProofLab.Erdos1011N41
