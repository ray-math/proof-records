import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row86 : Erdos1011Row := ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row87 : Erdos1011Row := ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row92 : Erdos1011Row := ⟨[(35, (1 : Int)), (38, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row95 : Erdos1011Row := ⟨[(36, (1 : Int)), (38, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row96 : Erdos1011Row := ⟨[(36, (1 : Int)), (39, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row97 : Erdos1011Row := ⟨[(37, (1 : Int)), (38, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row102 : Erdos1011Row := ⟨[(45, (1 : Int)), (48, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row103 : Erdos1011Row := ⟨[(45, (1 : Int)), (49, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row105 : Erdos1011Row := ⟨[(46, (1 : Int)), (48, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row106 : Erdos1011Row := ⟨[(46, (1 : Int)), (49, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row107 : Erdos1011Row := ⟨[(47, (1 : Int)), (48, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row111 : Erdos1011Row := ⟨[(56, (1 : Int)), (58, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk3 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row86,n41SharedConditionalS10A5L5R509J229T2Kind0Row87,n41SharedConditionalS10A5L5R509J229T2Kind0Row92,n41SharedConditionalS10A5L5R509J229T2Kind0Row95,n41SharedConditionalS10A5L5R509J229T2Kind0Row96,n41SharedConditionalS10A5L5R509J229T2Kind0Row97,n41SharedConditionalS10A5L5R509J229T2Kind0Row102,n41SharedConditionalS10A5L5R509J229T2Kind0Row103,n41SharedConditionalS10A5L5R509J229T2Kind0Row105,n41SharedConditionalS10A5L5R509J229T2Kind0Row106,n41SharedConditionalS10A5L5R509J229T2Kind0Row107,n41SharedConditionalS10A5L5R509J229T2Kind0Row111]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk3_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [86, 87, 92, 95, 96, 97, 102, 103, 105, 106, 107, 111] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk3_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk3, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk3_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row86_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row86 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row86_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row87_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row87 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row87_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row92_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row92 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row92_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row95_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row95 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row95_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row96_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row96 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row96_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row97_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row97 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row97_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row102_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row102 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row102_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row103_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row103 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row103_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row105_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row105 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row105_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row106_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row106 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row106_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row107_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row107 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row107_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row111_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row111 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row111_sub
end ProofLab.Erdos1011N41
