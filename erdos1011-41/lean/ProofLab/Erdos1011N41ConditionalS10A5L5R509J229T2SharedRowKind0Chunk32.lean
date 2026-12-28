import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1001 : Erdos1011Row := ⟨[(28, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1002 : Erdos1011Row := ⟨[(46, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1003 : Erdos1011Row := ⟨[(47, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1006 : Erdos1011Row := ⟨[(68, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1007 : Erdos1011Row := ⟨[(78, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1011 : Erdos1011Row := ⟨[(58, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1014 : Erdos1011Row := ⟨[(78, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1019 : Erdos1011Row := ⟨[(8, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1024 : Erdos1011Row := ⟨[(68, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1025 : Erdos1011Row := ⟨[(78, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1033 : Erdos1011Row := ⟨[(58, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1036 : Erdos1011Row := ⟨[(78, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk32 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row1001,n41SharedConditionalS10A5L5R509J229T2Kind0Row1002,n41SharedConditionalS10A5L5R509J229T2Kind0Row1003,n41SharedConditionalS10A5L5R509J229T2Kind0Row1006,n41SharedConditionalS10A5L5R509J229T2Kind0Row1007,n41SharedConditionalS10A5L5R509J229T2Kind0Row1011,n41SharedConditionalS10A5L5R509J229T2Kind0Row1014,n41SharedConditionalS10A5L5R509J229T2Kind0Row1019,n41SharedConditionalS10A5L5R509J229T2Kind0Row1024,n41SharedConditionalS10A5L5R509J229T2Kind0Row1025,n41SharedConditionalS10A5L5R509J229T2Kind0Row1033,n41SharedConditionalS10A5L5R509J229T2Kind0Row1036]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk32_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk32 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [1001, 1002, 1003, 1006, 1007, 1011, 1014, 1019, 1024, 1025, 1033, 1036] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk32_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk32, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk32_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1001_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1001 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk32_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1001_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1002_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1002 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1002_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1003_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1003 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1003_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1006_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1006 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1006_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1007_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1007 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1007_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1011_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1011 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1011_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1014_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1014 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1014_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1019_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1019 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1019_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1024_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1024 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1024_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1025_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1025 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1025_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1033_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1033 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1033_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1036_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1036 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1036_sub
end ProofLab.Erdos1011N41
