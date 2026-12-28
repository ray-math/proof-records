import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2323 : Erdos1011Row := ⟨[(39, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2325 : Erdos1011Row := ⟨[(58, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2327 : Erdos1011Row := ⟨[(78, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2332 : Erdos1011Row := ⟨[(15, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2333 : Erdos1011Row := ⟨[(17, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2336 : Erdos1011Row := ⟨[(35, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2337 : Erdos1011Row := ⟨[(37, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2339 : Erdos1011Row := ⟨[(39, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2341 : Erdos1011Row := ⟨[(58, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2343 : Erdos1011Row := ⟨[(78, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2347 : Erdos1011Row := ⟨[(45, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2349 : Erdos1011Row := ⟨[(48, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk73 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2323,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2325,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2327,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2332,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2333,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2336,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2337,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2339,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2341,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2343,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2347,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2349]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk73_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk73 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [2323, 2325, 2327, 2332, 2333, 2336, 2337, 2339, 2341, 2343, 2347, 2349] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk73_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk73, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk73_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2323_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2323 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk73_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2323_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2325_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2325 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2325_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2327_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2327 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2327_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2332_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2332 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2332_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2333_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2333 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2333_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2336_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2336 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2336_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2337_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2337 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2337_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2339_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2339 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2339_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2341_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2341 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2341_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2343_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2343 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2343_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2347_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2347 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2347_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2349_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2349 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2349_sub
end ProofLab.Erdos1011N41
